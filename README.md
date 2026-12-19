# The length of group programs for AND

[**Jiachen Ren**](https://orcid.org/0009-0003-6606-5413) · Southwest Petroleum University, China · 2026-12-18

[Read the paper (PDF)](https://zenodo.org/records/25365076/files/group-and.pdf?download=1) · [Zenodo DOI 10.5281/zenodo.25365076](https://doi.org/10.5281/zenodo.25365076) · [Download v1.0.0](https://github.com/JiachenRen/group-programs-for-and/releases/tag/v1.0.0) · [BibTeX](CITATION.bib)

How many instructions does a program over a fixed finite group need to compute AND? The paper proves a lower bound of $(1-o(1))n\log n/\log\log n$ with unrestricted repeated reads and an arbitrary accepting set.

> [!IMPORTANT]
> **Citation required.** If you use this work in research, a publication, a presentation or software, you must cite **Jiachen Ren** and link the [Zenodo DOI](https://doi.org/10.5281/zenodo.25365076). Use [BibTeX](CITATION.bib) or GitHub’s **Cite this repository** button.

## Proof and reproduction

Lean verifies the group-program lower bound and its asymptotic coefficient. The factorial example and the consequence for search are written arguments. See the [proof guide](supplement/README.md) and the [verification log](supplement/verification.txt).

Use Python 3.9 or later and Lean 4.12.0. Build or fetch the library cache for [Mathlib v4.12.0](https://github.com/leanprover-community/mathlib4/tree/v4.12.0). Run the following from the repository root with the absolute paths for your installation.

```sh
python -B -X utf8 supplement/check.py
python -B -X utf8 supplement/verify.py --lean /path/to/lean --mathlib /path/to/mathlib4
```

The finite check reproduces [checks.txt](supplement/checks.txt). The Lean driver compiles the local modules and reports the replay count.

```text
Replayed 76 theorem declarations from 5 local modules.
```

## Verify the archived files

The [release](https://github.com/JiachenRen/group-programs-for-and/releases/tag/v1.0.0) contains the original Zenodo PDF and ZIP. The [supplement](supplement/) preserves all 11 archived files byte for byte. GitHub also provides source archives of the complete repository at the tag.

Run `python -B scripts/verify.py` from the repository root to compare both Zenodo file hashes and every unpacked file. For offline verification, put the original PDF and ZIP in one directory and run `python -B scripts/verify.py --from-dir PATH`.

## Credit and licensing

The author supplied the main mathematical ideas. AI assisted with proofs, literature review, writing and computational checks.

The author’s text is licensed under [CC BY 4.0](LICENSE-CC-BY). The author’s code is licensed under [Apache 2.0](LICENSE). Applicable third-party notices and terms still apply. See [NOTICE](NOTICE) and [citation metadata](CITATION.cff).
