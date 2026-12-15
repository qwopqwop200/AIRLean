"""`python -m airlean ...` runs the command line, like the `airlean` script."""
import sys

from airlean.cli import main

sys.exit(main())
