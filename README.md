# Finite rational coverage for the twenty-two-term bound

## Original statement

The eleven listed gap values are exact. The first interval covers 104 of the 187 remaining reduced pairs, and the eleven gap intervals cover every other remaining pair.

## Source or original work

Hei Chun Leung and Chi Hoi Yip, Avoiding short progressions in Euclidean Ramsey theory II, first arXiv edition.

## Definitions and assumptions

Dimensions, lengths, coefficients and range restrictions are quantified explicitly in the proposition.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Avoiding short progressions in Euclidean Ramsey theory II

https://arxiv.org/pdf/2611.12360v1

File SHA-256: e132d466194de66f21b5642b1f19cb9f973e17471f07397ac90f4e40caab0e90

Section 4.1 and Table 1, pages 7 and 9

Table 1. Values used in the finite verification. $p$ $u$ $G_{p,22}(u)$ $p$ $u$ $G_{p,22}(u)$ $17$ $1$ $4$ $29$ $7$ $6$ $17$ $2$ $4$ $29$ $14$ $17/3$ $17$ $1/2$ $4$ $29$ $1/4$ $23/4$ $17$ $2/3$ $133/39$ $29$ $157/11$ $731/132$ $17$ $3/5$ $39/10$ $33$ $15/4$ $15/2$ $33$ $23/4$ $8$
For the remaining $187$ rational pairs in ( 21 ), Lemma 2.6 applied to the interval in ( 19 ) yields the exact test $\left\lceil\frac{18b-425a}{825}\right\rceil\leq\left\lfloor\frac{32b-400a}{825}\right\rfloor.$ This inequality holds for $104$ pairs. For each of the other $83$, take a row $(p,u,G_{p,22}(u))$ from Table 1, put $\delta=(s-G_{p,22}(u))/110$, with $s=4,6,8$ according to $p=17,29,33$, and test $\left\lceil\frac{2b(u-\delta)-a(p-2s)}{p}\right\rceil\leq\left\lfloor\frac{2b(u+\delta)-2as}{p}\right\rfloor.$ For every remaining pair, the inequality holds for at least one of the eleven rows. Thus these exact checks cover every pair in ( 21 ).
