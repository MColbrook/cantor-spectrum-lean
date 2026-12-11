#!/usr/bin/env python3
"""Check the submission metadata against a local copy of its upstream schema."""
import argparse
import hashlib
import json
from pathlib import Path

import jsonschema
import yaml


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("schema", type=Path, help="Local copy of mathlib-initiative formalization.yaml schema/v0.4.schema.json")
args = parser.parse_args()
schema_bytes = args.schema.read_bytes()
expected_schema = "25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce"
if hashlib.sha256(schema_bytes).hexdigest() != expected_schema:
    parser.error("Expected the standalone v0.4 schema with SHA-256 " + expected_schema)

root = Path(__file__).resolve().parents[1]
metadata_bytes = (root / "formalization.yaml").read_bytes()
# The pinned standalone schema contains no external references.
jsonschema.Draft7Validator(json.loads(schema_bytes)).validate(yaml.safe_load(metadata_bytes))
print("formalization.yaml SHA-256:", hashlib.sha256(metadata_bytes).hexdigest())
print("Upstream v0.4 schema SHA-256:", expected_schema)
print("Metadata validation passed.")
