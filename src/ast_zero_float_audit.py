#!/usr/bin/env python3
"""AST-based strict zero-float auditor for exact rational/symbolic verification code."""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_CALLS = {"float", "complex", "evalf", "N"}
FORBIDDEN_MODULES = {"numpy", "scipy", "math", "cmath", "random", "decimal"}
FORBIDDEN_ATTRS = {"evalf", "n"}


def audit_file(path: pathlib.Path) -> list[str]:
    errors: list[str] = []
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            errors.append(f"{path}:{node.lineno}: literal float/complex constant {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in FORBIDDEN_MODULES:
                    errors.append(f"{path}:{node.lineno}: forbidden import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root_mod = node.module.split(".")[0]
                if root_mod in FORBIDDEN_MODULES:
                    errors.append(f"{path}:{node.lineno}: forbidden from-import '{node.module}'")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                errors.append(f"{path}:{node.lineno}: forbidden call '{node.func.id}()'")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_ATTRS:
                errors.append(f"{path}:{node.lineno}: forbidden method '.{node.func.attr}()'")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if (
                isinstance(node.left, ast.Constant)
                and isinstance(node.left.value, int)
                and isinstance(node.right, ast.Constant)
                and isinstance(node.right.value, int)
            ):
                errors.append(f"{path}:{node.lineno}: raw int/int true-division produces float")
    return errors


def main() -> int:
    repo_root = pathlib.Path(__file__).resolve().parent.parent
    targets = [
        repo_root / "src" / "exact_verify.py",
        repo_root / "tests" / "test_exact_verify.py",
    ]
    all_errors: list[str] = []
    for target in targets:
        if not target.exists():
            all_errors.append(f"Missing target file: {target}")
        else:
            all_errors.extend(audit_file(target))
    if all_errors:
        print("AST ZERO-FLOAT AUDIT FAILED:")
        for err in all_errors:
            print("  -", err)
        return 1
    print(f"AST ZERO-FLOAT AUDIT PASSED ({len(targets)} files, 0 floating-point constructs).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
