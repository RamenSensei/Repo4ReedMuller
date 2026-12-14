# LaTeX sources

[Random Evaluation Rank of Reed–Muller Codes Near Erasure Capacity](../README.md)

| Manuscript | Main file | PDF |
| --- | --- | --- |
| Full paper | [tit.tex](tit.tex) | [tit.pdf](../pdf/tit.pdf) |

The main file contains the abstract and Sections I–III. It loads [coarse.tex](coarse.tex) for Sections IV–V, [blocks.tex](blocks.tex) for VI–VII, [signed.tex](signed.tex) for VIII and [end.tex](end.tex) for IX, the appendices, the acknowledgment and references.

## Build the paper

Run these commands here with [Tectonic](https://tectonic-typesetting.github.io/) installed. The manuscript was built with version 0.17.0.

```sh
mkdir -p build
tectonic --outdir build tit.tex
```

The result is `build/tit.pdf`. The first run may download TeX packages. The [manuscript index](../verification/README.md) uses the page numbers in the [checked-in PDF](../pdf/tit.pdf). Paths to supplementary checks in Appendix C are relative to [verification/](../verification/).
