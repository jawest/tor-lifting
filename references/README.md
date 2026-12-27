# References for the Tor-lifting note

The table pins versions and links directly to the author-submitted TeX, HTML and PDF. For Gemini, start with the HTML links or the local source below; use the versioned TeX if equation numbering, macros or exact hypotheses matter. The [literature review](../paper/literature-review.md) describes what overlaps with the note and what does not.

| Reference | Read or download | In this repository |
| --- | --- | --- |
| Guillaume Rond, *Bornes effectives des fonctions d’approximation des solutions formelles d’équations binomiales* ([1301.2418v1](https://arxiv.org/abs/1301.2418v1)) | [HTML](https://arxiv.org/html/1301.2418v1) · [TeX](https://arxiv.org/src/1301.2418v1) · [PDF](https://arxiv.org/pdf/1301.2418v1) | External links only |
| Hussein Mourtada, *Jet schemes of toric surfaces* ([1104.4297v1](https://arxiv.org/abs/1104.4297v1)) | [HTML](https://arxiv.org/html/1104.4297v1) · [TeX](https://arxiv.org/src/1104.4297v1) · [PDF](https://arxiv.org/pdf/1104.4297v1) | External links only |
| Tommaso de Fernex and Shih-Hsin Wang, *Arcs on rational double points in arbitrary characteristic* ([2508.12423v1](https://arxiv.org/abs/2508.12423v1)) | [HTML](https://arxiv.org/html/2508.12423v1) · [TeX](https://arxiv.org/src/2508.12423v1) · [PDF](https://arxiv.org/pdf/2508.12423v1) | External links only |
| Tommaso de Fernex and Roi Docampo, *Differentials on the arc space* ([1703.07505v3](https://arxiv.org/abs/1703.07505v3)) | [HTML](https://arxiv.org/html/1703.07505v3) · [TeX](https://arxiv.org/src/1703.07505v3) · [PDF](https://arxiv.org/pdf/1703.07505v3) | External links only |
| Roi Docampo, *Arcs on determinantal varieties* ([1011.1930v2](https://arxiv.org/abs/1011.1930v2)) | [HTML](https://arxiv.org/html/1011.1930v2) · [TeX](https://arxiv.org/src/1011.1930v2) · [PDF](https://arxiv.org/pdf/1011.1930v2) | External links only |
| Roi Docampo, Lance Edward Miller, and C. Eric Overton-Walker, *Derived jet and arc spaces* ([2604.08429v2](https://arxiv.org/abs/2604.08429v2)) | [HTML](https://arxiv.org/html/2604.08429v2) · [TeX](https://arxiv.org/src/2604.08429v2) · [PDF](https://arxiv.org/pdf/2604.08429v2) | External links only |
| Ayşe Sharland and Meral Tosun, *Matrix factorization of quotient singularities of type A and D* ([2609.28824v1](https://arxiv.org/abs/2609.28824v1)) | [HTML](https://arxiv.org/html/2609.28824v1) · [TeX](https://arxiv.org/src/2609.28824v1) · [PDF](https://arxiv.org/pdf/2609.28824v1) | [Author’s TeX](sharland-tosun-2609.28824v1/SharlandTosun-Matrix_Factorizations.tex), CC BY-SA 4.0 |

## Reading guide

- **1301.2418v1:** Effective approximation bounds for binomial equations; use it for the broader finite-lifting context.
- **1104.4297v1:** Components and dimensions of toric jet schemes; distinguish their geometry from testing one fixed jet.
- **2508.12423v1:** Sections 2–4 are the starting point for ADE arc components. This is the version discussed in the literature review; v2 is also available.
- **1703.07505v3:** Sections 6–7 explain invariant factors of jet-evaluated modules; compare those with the first Tor groups of a diagram.
- **1011.1930v2:** Use the matrix-orbit and diagonal-form viewpoint for comparison with the explicit divisibility calculations.
- **2604.08429v2:** Compare derived jet functors and their cotangent complexes; preserve the hypotheses on the classicality results.
- **2609.28824v1:** Sections 3.1–3.2 are the closest reference for the matrix factorization setup.

## Local reading copies

```sh
bash references/fetch-local.sh "$HOME/tor-lifting-references"
```

The helper downloads the versioned arXiv source bundles, falling back to the PDF if a source bundle is unavailable. It does not unpack or execute source files. It refuses to write inside this repository so that local reading copies do not become public commits.

The six link-only arXiv items carry the [arXiv non-exclusive distribution license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/license.html), which allows arXiv to distribute those versions but does not itself grant this repository permission to mirror them. Where a separately licensed equivalent version is found, record the version and license before adding a copy.
