Sharp s-nice recurrence without the van der Corput property
===========================================================

Sohail Farhangi, arXiv:2611.28496v2
https://arxiv.org/abs/2611.28496v2

The formalization code was generated entirely with OpenAI Codex.
Sharp.lean is the complete proof in a single file (6,516 lines).
It imports only Mathlib modules. No modular edition, comparison challenge,
or other research certificate is needed.

Build here, with elan installed:

    lake exe cache get
    lake build Sharp
    lake env lean -DwarningAsError=true Audit.lean
    lake env leanchecker -v Sharp

The first command obtains cached dependencies. The project pins Lean
4.36.0-rc1 and Mathlib 3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6.
Audit.lean checks the axiom dependencies of 1,103 declarations, including
184 private names. The only allowed axioms are propext, Classical.choice
and Quot.sound. The proof file has no placeholders.

Main entry points
-----------------

Read the definitions in Sharp.Paper first. In particular, sharp and
sharp₂ bundle the recurrence threshold, non-vdC conclusion, and witness
on one set. The nested result quantifies over a single family for all
real s > 2. For 2 < t < s the inclusion R_s ⊂ R_t is proper.

These are starting lines in Sharp.lean; prefix theorem names with
Sharp.Certified when using them after "import Sharp".

 Line  Name                             Preprint or subject
 5751  theorem_1_2                      Theorem 1.2
 5756  theorem_1_3                      Theorem 1.3
 5762  nested_section_5                 Section 5, nested strengthening
 5769  corollary_4_2                    Corollary 4.2
 5776  question_forrest                 Section 1, Forrest
 5782  question_mountakis               Section 1, Mountakis
 5810  theorem_2_1                      Theorem 2.1
 5825  lemma_A_1                        Lemma A.1
 5830  lemma_A_2                        Lemma A.2
 5836  lemma_A_2_sets                   Lemma A.2, indicators
 5842  lemma_A_3                        Lemma A.3
 5849  lemma_A_4                        Lemma A.4
 5857  odd_distances                    Remark A.6
 5886  proposition_2_2_power            Proposition 2.2, powers
 5896  proposition_2_2_liminf           Proposition 2.2, limit
 5909  arbitrary_scales                 Section 2, dilations
 5919  remark_B_2                       Remark B.2
 5958  lemma_3_1                        Lemma 3.1
 5969  lemma_3_2                        Lemma 3.2
 6016  proposition_4_1                  Proposition 4.1
 6037  proposition_4_1_groups           Remark B.3, group version
 6103  theorem_B_1                      Theorem B.1
 6109  boolean_characters               Appendix B, dual model
 6115  remark_B_3_atom                  Remark B.3, atom
 6122  remark_B_3_mean                  Remark B.3, complex mean
 6132  remark_B_3_real                  Remark B.3, real mean
 6142  nested_boolean                   Appendix B, simultaneous strengthening
 6473  generators                       Section 5, finite sums
 6477  dual_IP                          Section 5, dual class
 6484  question_5_2_iff_zelada_1_4      Section 5, Question 5.2

The equivalence in the last target is not an answer to Question 5.2.
The arbitrary-host Conjecture 5.1 and the improvement in Remark A.5
are not scope claims of this certificate.

Source sections in dependency order
------------------------------------

   68  Statements         Self-contained manuscript vocabulary
  233  Cube               The Boolean cube and normalized averages
  326  Walsh              Walsh analysis on the Boolean cube
  444  Sphere             Krawtchouk polynomials and adjacent degrees
  562  Scalar             The two-point inequality in Appendix A
  686  Pair               Reverse hypercontractivity on one Boolean coordinate
  785  Noise              Independent Boolean flips and reverse hypercontractivity
  867  Spectrum           The exact spectrum of Hamming spheres and independent noise
  986  Edges              Hamming edges as ordered pairs
 1144  Middle             A coefficient estimate for the middle degrees
 1273  Estimates          All degrees, including the parity obstruction
 1374  LogError           Uniform logarithmic errors
 1443  Comparison         Uniform comparison of adjacent sphere averages with independent noise
 1555  Density            Density Frankl–Rödl with uniform error
 1615  Recurrence         Probability-preserving actions and exact recurrence predicates
 1709  Incidence          Integrable incidence and edge averages
 1780  Block              Finite recurrence blocks
 1870  Tensor             Jensen and Cartesian powers, simultaneously for all ambient groups
 1945  Limit              Removing the constant at the endpoint exponent
 2002  Catalogue          A universal countable list of labelled blocks for Section 5
 2083  ReturnBlocks       From blocks to recurrence in probability spaces
 2129  Orbit              The orbit calculation, Proposition 2.2 and Section 5
 2208  FiniteLaw          Finite Gaussian laws under arbitrary index maps
 2287  Extension          A countable extension theorem via compactness of couplings
 2353  Joint              Realizing arbitrary real positive-definite covariances
 2433  Stationary         Stationarity without a commutativity assumption
 2484  NormalSum          Two-coordinate sum in a multivariate normal law
 2521  Tail               Explicit one-dimensional Gaussian tail estimates
 2624  GaussianEvents     Gaussian exceedances and the uniform ratio limit
 2700  TimeChange         From natural-number recurrence to integer actions
 2746  Obstruction        Proposition 4.1 and its countable group extension
 2831  Parameters         Exact spectral parameters
 2898  Circle             The circle, characters and the measure convention of Definition 1.1
 2971  Kernel             The sharp upper bound for dominated constant kernels
 3060  Gram               The integrated Gram form and its mean lower bound
 3131  Phases             Sharp atom bound for characters on any dual parameter space
 3198  Optimal            Optimality for the circle and strictness below the endpoint
 3245  Moduli             An exact Chinese remainder embedding of the Hamming cube
 3360  Trig               Finite real, even trigonometric polynomials
 3508  Factor             Real, even, normalized positive factors
 3618  Cosine             Exact residues and the quadratic CRT approximation
 3733  Local              Prime selection and positive local polynomials
 3804  Weak               Probability measures on the circle are determined, topologically, by their Fourier coefficients
 3873  Digits             Dissociation and unique bounded digits
 4010  Product            Finite Riesz products and their Fourier recursion
 4125  Weighted           Positive densities and stabilized coefficients
 4191  Riesz              The complete separated product formula
 4278  Mixture            Adding the optimal atom
 4358  Nested             The simultaneous nested construction for all real exponents
 4456  Wrap               The exact CRT difference set, including the wraparound representative
 4522  AnyScales          The recurrence argument needs no lacunarity of the dilations
 4585  BlockStatements    Fixed-modulus and exact maximum forms of the finite-block statements
 4657  Limsup             The limsup over forward images in Definition 1.1
 4726  Consequences       Consequences in the introduction and the forward-image formulation
 4791  BooleanBlocks      Disjoint Hamming blocks and cofinite recurrence in the Boolean group
 4862  BooleanLaw         Finite Walsh probability laws
 4928  WalshMixture       Tuning a character law at every Hamming radius
 4988  BooleanDual        All sign characters of the Boolean group and the optimal atom bound
 5068  BooleanProduct     Combining the finite character laws without losing their marginals
 5128  BooleanSkew        The probability-preserving sign extension
 5209  Observable         Optimizing the integral of an observable
 5273  SpinObservable     A bounded real observable with the optimal mean
 5357  GroupWitness       Dynamical vdC witnesses and comparison with the general mean bound
 5432  BooleanMain        Appendix B: the full result for the countably infinite Boolean group
 5494  BooleanAtom        Attainment of the optimal mass in the Boolean character model
 5534  CharacterSpace     The coordinate parametrization omits no characters
 5592  BooleanGaussian    The Boolean Gaussian obstruction, with a common family of events for every lower exponent
 5644  Bridges            Bridges from the proof library to the independent formulations
 5735  MainTargets        Certificate targets for the introduction, Corollary 4.2 and Section 5
 5794  CubeTargets        Certificate targets for Theorem 2.1 and Appendix A
 5869  BlockTargets       Certificate targets for the block bounds and CRT transfer
 5942  FourierTargets     Certificate targets for the local polynomial and separated product
 6000  GaussianTargets    The Gaussian tail obstruction over the integers and arbitrary countable groups
 6060  UnitNorm           The unit-norm formulation of the optimality bound
 6087  BooleanTargets     Certificate targets for Appendix B
 6168  Questions          Section 5: statements of two questions (not assumed)
 6219  IPSums             Blocking arbitrary positive generators into a strictly increasing list
 6343  IPTrimming         Uniformity by removing a summable set of bad endpoints
 6411  SignedTimes        Removing signs and polynomial zeros
 6457  QuestionTargets    Auxiliary equivalences stated in Section 5

The modular edition has a detailed COVERAGE.md and a separate challenge.
For the build record see ../VERIFICATION.md. See LICENSE and NOTICE for
license and attribution details.
