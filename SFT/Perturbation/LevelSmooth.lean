import SFT.Building.MapEvaluation

/-!
# Functions which are smooth on every level, together with all changes of the domain

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12.3 and §18.1 (small disk structures which depend on the building), §15 (cut-off functions).

The data which are chosen near a building (weights, positions of additional points, small disk structures) are functions `F(b, u)` of finitely many parameters `b ∈ B` and of a map `u : S → M`, seen on
a compact part `K` of the surface `S`.  On the level `l` the map `u` varies in a space of maps of class `H^{3+l}`, so `(u, x) ↦ u(x)` is of class `C^{l+1}` only, and a function such as the position of a
transversal intersection point is of class `C^{l+1}` on the level `l`, and not better.  This property has to be preserved if the surface is changed by diffeomorphisms which depend on parameters and on
`u` itself, `u ↦ u ∘ θ_{b, u}`; for a map `F` which is only sc-smooth this is not clear.  The following condition has all these properties:

*for every `r ≥ 1` and every family `(b_p, u_p)`, `p` in a Banach space, with `p ↦ b_p` and `(p, x) ↦ u_p(x)` of class `C^r` near `{p₀} × K`, the function `p ↦ F(b_p, u_p)` is of class `C^r` near `p₀`.*

* `IsFam`: the families of class `C^r`; `IsDom`: the domains, which are open along families and depend on `u|_K` only; **`LevelSmoothOn`**: the condition, on a domain.
* `LevelSmoothOn.prodMk`, `.pi`, `.smooth_comp`, `.add`, `.mul`, `.smul`, `.sum`, `.prod`, `.div`: pairs, smooth functions, sums, products, quotients.
* `levelSmoothOn_param`, **`levelSmoothOn_eval`**: smooth functions of `b`; the value `u(x(b))` at a point.
* **`LevelSmoothOn.comp_map`**: `F(c(b), x ↦ q(b, x, u(θ_b(x))))`; **`LevelSmoothOn.subst`**: `F((b, ξ(b, u)), u)`, where the parameter is again a function of this kind.
* **`levelSmoothOn_sol`**: the solution `x = ξ(b, u)` of an equation `𝓔((b, x), u) = 0`, unique in a compact set `C` and non-degenerate; the domain `solSet` is open along families.
  **`mem_solSet_of_contraction`**: the equation `x = W((b, x), u)` with `|∂_x W| ≤ 1/2`.
* **`LevelSmoothOn.isScSmooth`**: such a function is sc-smooth on every space of maps.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT.Perturbation

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
  {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-! ## 1. Families of class `C^r` -/

/-- **A family `(b_p, u_p)` of parameters and maps, of class `C^r` at `p₀`**: `p ↦ b_p` is of class `C^r` at `p₀`, and `(p, x) ↦ u_p(x)` is of class `C^r` at `(p₀, x)` for all `x ∈ K`. -/
structure IsFam (K : Set S) (r : ℕ) (b : P → B) (u : P → S → M) (p₀ : P) : Prop where
  par : ContDiffAt ℝ r b p₀
  map : ∀ x ∈ K, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, M) r (fun q : P × S => u q.1 q.2) (p₀, x)

namespace IsFam

variable {K : Set S} {r : ℕ} {b : P → B} {u : P → S → M} {p₀ : P}

theorem of_le (h : IsFam K r b u p₀) {r' : ℕ} (hr : r' ≤ r) : IsFam K r' b u p₀ :=
  ⟨h.par.of_le (by exact_mod_cast hr), fun x hx => (h.map x hx).of_le (by exact_mod_cast hr)⟩

theorem subset (h : IsFam K r b u p₀) {K' : Set S} (hK : K' ⊆ K) : IsFam K' r b u p₀ := ⟨h.par, fun x hx => h.map x (hK hx)⟩

/-- Another parameter `b`. -/
theorem withPar (h : IsFam K r b u p₀) {B' : Type} [NormedAddCommGroup B'] [NormedSpace ℝ B'] {b' : P → B'} (hb : ContDiffAt ℝ r b' p₀) : IsFam K r b' u p₀ := ⟨hb, h.map⟩

/-- A change of the parameter `p`. -/
theorem comp {P' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P'] {f : P' → P} {p₁ : P'} (h : IsFam K r b u (f p₁)) (hf : ContDiffAt ℝ r f p₁) :
    IsFam K r (fun p => b (f p)) (fun p => u (f p)) p₁ where
  par := h.par.comp p₁ hf
  map x hx := by
    have h1 : ContMDiffAt (𝓘(ℝ, P').prod 𝓘(ℝ, E2)) (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) r (fun q : P' × S => (f q.1, q.2)) (p₁, x) :=
      (ContMDiffAt.comp (p₁, x) (I' := 𝓘(ℝ, P')) hf.contMDiffAt contMDiffAt_fst).prodMk contMDiffAt_snd
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (g := fun q : P × S => u q.1 q.2) (p₁, x) (h.map x hx) h1

/-- The family with an additional parameter `x`. -/
theorem addVar {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (h : IsFam K r b u p₀) (x : X) :
    IsFam K r (fun q : P × X => (b q.1, q.2)) (fun q : P × X => u q.1) (p₀, x) := by
  have h1 : IsFam K r (fun q : P × X => b q.1) (fun q : P × X => u q.1) (p₀, x) := IsFam.comp (f := fun q : P × X => q.1) (p₁ := (p₀, x)) h contDiffAt_fst
  exact h1.withPar (h1.par.prodMk contDiffAt_snd)

/-- The value at a point which depends on `p`. -/
theorem eval (h : IsFam K r b u p₀) {x : P → S} (hx : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E2) r x p₀) (h0 : x p₀ ∈ K) : ContDiffAt ℝ r (fun p => u p (x p)) p₀ :=
  contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (g := fun q : P × S => u q.1 q.2) (f := fun p => (p, x p)) p₀ (h.map _ h0) (contMDiffAt_id.prodMk hx))

end IsFam

/-! ## 2. The condition -/

/-- **Domains**: sets of pairs `(b, u)` which are open along families of class `C¹` and depend on `u|_K` only. -/
structure IsDom (K : Set S) (𝒰 : Set (B × (S → M))) : Prop where
  isOpen : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] {b : P → B} {u : P → S → M} {p₀ : P},
    IsFam K 1 b u p₀ → (b p₀, u p₀) ∈ 𝒰 → ∀ᶠ p in 𝓝 p₀, (b p, u p) ∈ 𝒰
  congr : ∀ {b : B} {u u' : S → M}, (b, u) ∈ 𝒰 → EqOn u u' K → (b, u') ∈ 𝒰

/-- **Functions which are smooth on every level**: `F(b, u)` depends on `u|_K` only, and `p ↦ F(b_p, u_p)` is of class `C^r` for every family of class `C^r`, `r ≥ 1`. -/
structure LevelSmoothOn (K : Set S) (𝒰 : Set (B × (S → M))) (F : B → (S → M) → V) : Prop where
  dom : IsDom K 𝒰
  contDiffAt : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] {r : ℕ}, 1 ≤ r → ∀ {b : P → B} {u : P → S → M} {p₀ : P},
    IsFam K r b u p₀ → (b p₀, u p₀) ∈ 𝒰 → ContDiffAt ℝ r (fun p => F (b p) (u p)) p₀
  eq_of_eqOn : ∀ {b : B} {u u' : S → M}, (b, u) ∈ 𝒰 → EqOn u u' K → F b u = F b u'

section Domains

variable {K : Set S} {𝒰 𝒰' : Set (B × (S → M))}

theorem IsDom.inter (h : IsDom K 𝒰) (h' : IsDom K 𝒰') : IsDom K (𝒰 ∩ 𝒰') :=
  ⟨fun hf h0 => (h.isOpen hf h0.1).and (h'.isOpen hf h0.2), fun h0 he => ⟨h.congr h0.1 he, h'.congr h0.2 he⟩⟩

theorem IsDom.superset (h : IsDom K 𝒰) {K' : Set S} (hK : K ⊆ K') : IsDom K' 𝒰 := ⟨fun hf h0 => h.isOpen (hf.subset hK) h0, fun h0 he => h.congr h0 (he.mono hK)⟩

/-- Finite intersections. -/
theorem IsDom.forall {ι : Type} [Finite ι] {𝒰 : ι → Set (B × (S → M))} (h : ∀ i, IsDom K (𝒰 i)) : IsDom K {q | ∀ i, q ∈ 𝒰 i} :=
  ⟨fun hf h0 => eventually_all.2 fun i => (h i).isOpen hf (h0 i), fun h0 he i => (h i).congr (h0 i) he⟩

/-- The set of all `(b, u)` with `b` in an open set. -/
theorem isDom_par {O : Set B} (hO : IsOpen O) : IsDom K {q : B × (S → M) | q.1 ∈ O} :=
  ⟨fun hf h0 => hf.par.continuousAt.eventually (hO.mem_nhds h0), fun h0 _ => h0⟩

theorem isDom_univ : IsDom K (univ : Set (B × (S → M))) := ⟨fun _ _ => Eventually.of_forall fun _ => mem_univ _, fun _ _ => mem_univ _⟩

end Domains

namespace LevelSmoothOn

variable {K : Set S} {𝒰 𝒰' : Set (B × (S → M))} {F F' : B → (S → M) → V}

theorem mono (h : LevelSmoothOn K 𝒰 F) (h' : IsDom K 𝒰') (hs : 𝒰' ⊆ 𝒰) : LevelSmoothOn K 𝒰' F :=
  ⟨h', fun hr _ _ _ hf h0 => h.contDiffAt hr hf (hs h0), fun h0 he => h.eq_of_eqOn (hs h0) he⟩

/-- A larger compact set. -/
theorem superset (h : LevelSmoothOn K 𝒰 F) {K' : Set S} (hK : K ⊆ K') : LevelSmoothOn K' 𝒰 F :=
  ⟨h.dom.superset hK, fun hr _ _ _ hf h0 => h.contDiffAt hr (hf.subset hK) h0, fun h0 he => h.eq_of_eqOn h0 (he.mono hK)⟩

/-- Functions which are equal on the domain. -/
theorem congr (h : LevelSmoothOn K 𝒰 F) (he : ∀ b u, (b, u) ∈ 𝒰 → F' b u = F b u) : LevelSmoothOn K 𝒰 F' where
  dom := h.dom
  contDiffAt hr _ _ _ hf h0 := (h.contDiffAt hr hf h0).congr_of_eventuallyEq ((h.dom.isOpen (hf.of_le hr) h0).mono fun _ hp => he _ _ hp)
  eq_of_eqOn h0 hu := (he _ _ h0).trans ((h.eq_of_eqOn h0 hu).trans (he _ _ (h.dom.congr h0 hu)).symm)

/-- The preimage of an open set is a domain. -/
theorem preimage (h : LevelSmoothOn K 𝒰 F) {O : Set V} (hO : IsOpen O) : IsDom K {q | q ∈ 𝒰 ∧ F q.1 q.2 ∈ O} where
  isOpen hf h0 := (h.dom.isOpen hf h0.1).and ((h.contDiffAt le_rfl hf h0.1).continuousAt.eventually (hO.mem_nhds h0.2))
  congr h0 he := ⟨h.dom.congr h0.1 he, by have h1 := h0.2; rwa [h.eq_of_eqOn h0.1 he] at h1⟩

/-! ## 3. Sums, products, smooth functions -/

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem prodMk (h : LevelSmoothOn K 𝒰 F) {G : B → (S → M) → W} (h' : LevelSmoothOn K 𝒰 G) : LevelSmoothOn K 𝒰 fun b u => (F b u, G b u) :=
  ⟨h.dom, fun hr _ _ _ hf h0 => (h.contDiffAt hr hf h0).prodMk (h'.contDiffAt hr hf h0), fun h0 he => Prod.ext (h.eq_of_eqOn h0 he) (h'.eq_of_eqOn h0 he)⟩

theorem pi {ι : Type} [Fintype ι] {W : ι → Type} [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)] {G : ∀ i, B → (S → M) → W i} (hd : IsDom K 𝒰)
    (h : ∀ i, LevelSmoothOn K 𝒰 (G i)) : LevelSmoothOn K 𝒰 fun b u i => G i b u :=
  ⟨hd, fun hr _ _ _ hf h0 => contDiffAt_pi.2 fun i => (h i).contDiffAt hr hf h0, fun h0 he => funext fun i => (h i).eq_of_eqOn h0 he⟩

/-- **A smooth function of `F`.** -/
theorem smooth_comp (h : LevelSmoothOn K 𝒰 F) {g : V → W} (hg : ∀ b u, (b, u) ∈ 𝒰 → ContDiffAt ℝ ∞ g (F b u)) : LevelSmoothOn K 𝒰 fun b u => g (F b u) where
  dom := h.dom
  contDiffAt hr b u p₀ hf h0 := ((hg _ _ h0).of_le (by exact_mod_cast le_top)).comp p₀ (h.contDiffAt hr hf h0)
  eq_of_eqOn h0 he := congrArg g (h.eq_of_eqOn h0 he)

theorem clm_comp (h : LevelSmoothOn K 𝒰 F) (T : V →L[ℝ] W) : LevelSmoothOn K 𝒰 fun b u => T (F b u) := h.smooth_comp fun _ _ _ => T.contDiff.contDiffAt

/-- **Sums.** -/
theorem add (h : LevelSmoothOn K 𝒰 F) (h' : LevelSmoothOn K 𝒰 F') : LevelSmoothOn K 𝒰 fun b u => F b u + F' b u :=
  (h.prodMk h').smooth_comp (g := fun v : V × V => v.1 + v.2) fun _ _ _ => contDiffAt_fst.add contDiffAt_snd

theorem neg (h : LevelSmoothOn K 𝒰 F) : LevelSmoothOn K 𝒰 fun b u => -F b u := h.smooth_comp fun _ _ _ => contDiffAt_id.neg

theorem sub (h : LevelSmoothOn K 𝒰 F) (h' : LevelSmoothOn K 𝒰 F') : LevelSmoothOn K 𝒰 fun b u => F b u - F' b u :=
  (h.prodMk h').smooth_comp (g := fun v : V × V => v.1 - v.2) fun _ _ _ => contDiffAt_fst.sub contDiffAt_snd

/-- **Products.** -/
theorem smul {f : B → (S → M) → ℝ} (hf : LevelSmoothOn K 𝒰 f) (h : LevelSmoothOn K 𝒰 F) : LevelSmoothOn K 𝒰 fun b u => f b u • F b u :=
  (hf.prodMk h).smooth_comp (g := fun v : ℝ × V => v.1 • v.2) fun _ _ _ => contDiffAt_fst.smul contDiffAt_snd

theorem mul {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {f g : B → (S → M) → 𝔸} (hf : LevelSmoothOn K 𝒰 f) (hg : LevelSmoothOn K 𝒰 g) :
    LevelSmoothOn K 𝒰 fun b u => f b u * g b u :=
  (hf.prodMk hg).smooth_comp (g := fun v : 𝔸 × 𝔸 => v.1 * v.2) fun _ _ _ => contDiffAt_fst.mul contDiffAt_snd

theorem div {f g : B → (S → M) → ℝ} (hf : LevelSmoothOn K 𝒰 f) (hg : LevelSmoothOn K 𝒰 g) (h0 : ∀ b u, (b, u) ∈ 𝒰 → g b u ≠ 0) :
    LevelSmoothOn K 𝒰 fun b u => f b u / g b u :=
  (hf.prodMk hg).smooth_comp (g := fun v : ℝ × ℝ => v.1 / v.2) fun b u h => contDiffAt_fst.div contDiffAt_snd (h0 b u h)

/-- **Finite sums.** -/
theorem sum {ι : Type} (s : Finset ι) {G : ι → B → (S → M) → V} (hd : IsDom K 𝒰) (h : ∀ i ∈ s, LevelSmoothOn K 𝒰 (G i)) :
    LevelSmoothOn K 𝒰 fun b u => ∑ i ∈ s, G i b u :=
  ⟨hd, fun hr _ _ _ hf h0 => ContDiffAt.sum fun i hi => (h i hi).contDiffAt hr hf h0, fun h0 he => Finset.sum_congr rfl fun i hi => (h i hi).eq_of_eqOn h0 he⟩

/-- **Finite products.** -/
theorem prod {ι : Type} (s : Finset ι) {𝔸 : Type} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : ι → B → (S → M) → 𝔸} (hd : IsDom K 𝒰) (h : ∀ i ∈ s, LevelSmoothOn K 𝒰 (G i)) :
    LevelSmoothOn K 𝒰 fun b u => ∏ i ∈ s, G i b u :=
  ⟨hd, fun hr _ _ _ hf h0 => contDiffAt_prod fun i hi => (h i hi).contDiffAt hr hf h0, fun h0 he => Finset.prod_congr rfl fun i hi => (h i hi).eq_of_eqOn h0 he⟩

end LevelSmoothOn

/-! ## 4. Functions of the parameters, values at points -/

section Basic

variable {K : Set S}

/-- **Smooth functions of the parameters.** -/
theorem levelSmoothOn_param {O : Set B} (hO : IsOpen O) {f : B → V} (hf : ContDiffOn ℝ ∞ f O) : LevelSmoothOn K {q : B × (S → M) | q.1 ∈ O} fun b _ => f b where
  dom := isDom_par hO
  contDiffAt _ b _ p₀ h h0 := ((hf.contDiffAt (hO.mem_nhds h0)).of_le (by exact_mod_cast le_top)).comp p₀ h.par
  eq_of_eqOn _ _ := rfl

theorem levelSmoothOn_const (c : V) : LevelSmoothOn K (univ : Set (B × (S → M))) fun _ _ => c := ⟨isDom_univ, fun _ _ _ _ _ _ => contDiffAt_const, fun _ _ => rfl⟩

/-- **The value of the map at a point `x(b)` of `K`.** -/
theorem levelSmoothOn_eval {O : Set B} (hO : IsOpen O) {x : B → S} (hx : ∀ b ∈ O, ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, E2) ∞ x b) (hK : ∀ b ∈ O, x b ∈ K) :
    LevelSmoothOn K {q : B × (S → M) | q.1 ∈ O} fun b u => u (x b) where
  dom := isDom_par hO
  contDiffAt _ b _ p₀ h h0 := h.eval (ContMDiffAt.comp (I' := 𝓘(ℝ, B)) p₀ ((hx _ h0).of_le (by exact_mod_cast le_top)) h.par.contMDiffAt) (hK _ h0)
  eq_of_eqOn h0 he := he (hK _ h0)

end Basic

/-! ## 5. Changes of the domain, of the target and of the parameters -/

section Change

variable {K : Set S} {𝒰 : Set (B × (S → M))} {F : B → (S → M) → V}

/-- **Change of the surface and of the target**: with `F` also `F(c(b), x ↦ q(b, x, u(θ_b(x))))` satisfies the condition, for a smooth family of maps `θ_b : K → K'` and a smooth `q`. -/
theorem LevelSmoothOn.comp_map (h : LevelSmoothOn K 𝒰 F) {B' : Type} [NormedAddCommGroup B'] [NormedSpace ℝ B'] {S' : Type} [TopologicalSpace S'] [ChartedSpace E2 S']
    {M' : Type} [NormedAddCommGroup M'] [NormedSpace ℝ M'] {K' : Set S'} {O : Set B'} (hO : IsOpen O) {c : B' → B} (hc : ContDiffOn ℝ ∞ c O) {θ : B' → S → S'}
    (hθ : ∀ b ∈ O, ∀ x ∈ K, ContMDiffAt (𝓘(ℝ, B').prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : B' × S => θ q.1 q.2) (b, x)) (hK : ∀ b ∈ O, ∀ x ∈ K, θ b x ∈ K')
    {q : B' × (S × M') → M} (hq : ∀ b ∈ O, ∀ x ∈ K, ∀ w, ContMDiffAt (𝓘(ℝ, B').prod (𝓘(ℝ, E2).prod 𝓘(ℝ, M'))) 𝓘(ℝ, M) ∞ q (b, (x, w))) :
    LevelSmoothOn K' {y : B' × (S' → M') | y.1 ∈ O ∧ (c y.1, fun x => q (y.1, (x, y.2 (θ y.1 x)))) ∈ 𝒰} fun b u => F (c b) fun x => q (b, (x, u (θ b x))) := by
  have key : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {r : ℕ} {b : P → B'} {u : P → S' → M'} {p₀ : P}, IsFam K' r b u p₀ → b p₀ ∈ O →
      IsFam K r (fun p => c (b p)) (fun p x => q (b p, (x, u p (θ (b p) x)))) p₀ := by
    intro P _ _ r b u p₀ hf h0
    have hle : (r : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    refine ⟨((hc.contDiffAt (hO.mem_nhds h0)).of_le hle).comp p₀ hf.par, fun x hx => ?_⟩
    have h1 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, B') r (fun y : P × S => b y.1) (p₀, x) := ContMDiffAt.comp (I' := 𝓘(ℝ, P)) (p₀, x) hf.par.contMDiffAt contMDiffAt_fst
    have h2 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) r (fun y : P × S => θ (b y.1) y.2) (p₀, x) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, B').prod 𝓘(ℝ, E2)) (g := fun q : B' × S => θ q.1 q.2) (p₀, x) ((hθ _ h0 x hx).of_le hle) (h1.prodMk contMDiffAt_snd)
    have h3 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, M') r (fun y : P × S => u y.1 (θ (b y.1) y.2)) (p₀, x) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (g := fun q : P × S' => u q.1 q.2) (p₀, x) (hf.map _ (hK _ h0 x hx)) (contMDiffAt_fst.prodMk h2)
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, B').prod (𝓘(ℝ, E2).prod 𝓘(ℝ, M'))) (g := q) (p₀, x) ((hq _ h0 x hx _).of_le hle) (h1.prodMk (contMDiffAt_snd.prodMk h3))
  have he : ∀ {b : B'} {u u' : S' → M'}, b ∈ O → EqOn u u' K' → EqOn (fun x => q (b, (x, u (θ b x)))) (fun x => q (b, (x, u' (θ b x)))) K := fun hb he x hx => by
    simp only [he (hK _ hb x hx)]
  exact ⟨⟨fun hf h0 => (hf.par.continuousAt.eventually (hO.mem_nhds h0.1)).and (h.dom.isOpen (key hf h0.1) h0.2), fun h0 hu => ⟨h0.1, h.dom.congr h0.2 (he h0.1 hu)⟩⟩,
    fun hr _ _ _ hf h0 => h.contDiffAt hr (key hf h0.1) h0.2, fun h0 hu => h.eq_of_eqOn h0.2 (he h0.1 hu)⟩

/-- **The parameter as a function of the same kind**: `F((b, ξ(b, u)), u)`. -/
theorem LevelSmoothOn.subst {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {𝒲 : Set ((B × W) × (S → M))} {G : B × W → (S → M) → V} (h : LevelSmoothOn K 𝒲 G)
    {ξ : B → (S → M) → W} (hξ : LevelSmoothOn K 𝒰 ξ) : LevelSmoothOn K {y | y ∈ 𝒰 ∧ ((y.1, ξ y.1 y.2), y.2) ∈ 𝒲} fun b u => G (b, ξ b u) u := by
  have key : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] {r : ℕ} {b : P → B} {u : P → S → M} {p₀ : P}, 1 ≤ r → IsFam K r b u p₀ →
      (b p₀, u p₀) ∈ 𝒰 → IsFam K r (fun p => (b p, ξ (b p) (u p))) u p₀ := fun hr hf h0 => hf.withPar (hf.par.prodMk (hξ.contDiffAt hr hf h0))
  refine ⟨⟨fun hf h0 => (hξ.dom.isOpen hf h0.1).and (h.dom.isOpen (key le_rfl hf h0.1) h0.2), fun {b u u'} h0 he => ⟨hξ.dom.congr h0.1 he, ?_⟩⟩,
    fun hr _ _ _ hf h0 => h.contDiffAt hr (key hr hf h0.1) h0.2, fun {b u u'} h0 he => ?_⟩
  · have h1 := h.dom.congr h0.2 he
    change ((b, ξ b u'), u') ∈ 𝒲
    rw [← hξ.eq_of_eqOn h0.1 he]; exact h1
  · rw [← hξ.eq_of_eqOn h0.1 he]; exact h.eq_of_eqOn h0.2 he

end Change

/-! ## 6. Solutions of equations -/

section Solutions

variable {K : Set S} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **The pairs `(b, u)` for which the equation `𝓔((b, x), u) = 0` has exactly one solution `x` in `C`**, in the interior of `C` and non-degenerate. -/
def solSet (𝒲 : Set ((B × X) × (S → M))) (𝓔 : B × X → (S → M) → Y) (C : Set X) : Set (B × (S → M)) :=
  {q | (∀ x ∈ C, ((q.1, x), q.2) ∈ 𝒲) ∧ ∃ x ∈ interior C, 𝓔 (q.1, x) q.2 = 0 ∧ (∃ A : X ≃L[ℝ] Y, HasFDerivAt (fun x => 𝓔 (q.1, x) q.2) (A : X →L[ℝ] Y) x) ∧
    ∀ x' ∈ C, 𝓔 (q.1, x') q.2 = 0 → x' = x}

open Classical in
/-- **The solution `ξ(b, u)`** in `C` of the equation `𝓔((b, x), u) = 0`. -/
def sol (𝒲 : Set ((B × X) × (S → M))) (𝓔 : B × X → (S → M) → Y) (C : Set X) (b : B) (u : S → M) : X := if h : (b, u) ∈ solSet 𝒲 𝓔 C then h.2.choose else 0

variable {𝒲 : Set ((B × X) × (S → M))} {𝓔 : B × X → (S → M) → Y} {C : Set X}

theorem sol_spec {b : B} {u : S → M} (h : (b, u) ∈ solSet 𝒲 𝓔 C) : sol 𝒲 𝓔 C b u ∈ interior C ∧ 𝓔 (b, sol 𝒲 𝓔 C b u) u = 0 ∧
    (∃ A : X ≃L[ℝ] Y, HasFDerivAt (fun x => 𝓔 (b, x) u) (A : X →L[ℝ] Y) (sol 𝒲 𝓔 C b u)) ∧ ∀ x' ∈ C, 𝓔 (b, x') u = 0 → x' = sol 𝒲 𝓔 C b u := by
  rw [sol, dif_pos h]; exact h.2.choose_spec

theorem eq_sol {b : B} {u : S → M} (h : (b, u) ∈ solSet 𝒲 𝓔 C) {x : X} (hx : x ∈ C) (h0 : 𝓔 (b, x) u = 0) : sol 𝒲 𝓔 C b u = x := ((sol_spec h).2.2.2 x hx h0).symm

theorem solSet_congr (h : LevelSmoothOn K 𝒲 𝓔) {b : B} {u u' : S → M} (h0 : (b, u) ∈ solSet 𝒲 𝓔 C) (he : EqOn u u' K) : (b, u') ∈ solSet 𝒲 𝓔 C := by
  obtain ⟨h1, x, hx, h2, ⟨A, hA⟩, h3⟩ := h0
  have h4 : ∀ x ∈ C, 𝓔 (b, x) u = 𝓔 (b, x) u' := fun x hx => h.eq_of_eqOn (h1 x hx) he
  refine ⟨fun x hx => h.dom.congr (h1 x hx) he, x, hx, (h4 x (interior_subset hx)).symm.trans h2, ⟨A, hA.congr_of_eventuallyEq ?_⟩, fun x' hx' h' => h3 x' hx' ((h4 x' hx').trans h')⟩
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy using (h4 y (interior_subset hy)).symm

variable [CompleteSpace X] [CompleteSpace Y]

/-- Along a family the solutions are given by the implicit function theorem. -/
theorem exists_solFam (h : LevelSmoothOn K 𝒲 𝓔) (hC : IsCompact C) [CompleteSpace P] {r : ℕ} (hr : 1 ≤ r) {b : P → B} {u : P → S → M} {p₀ : P} (hf : IsFam K r b u p₀)
    (h0 : (b p₀, u p₀) ∈ solSet 𝒲 𝓔 C) : ∃ ψ : P → X, ContDiffAt ℝ r ψ p₀ ∧ ∀ᶠ p in 𝓝 p₀, (b p, u p) ∈ solSet 𝒲 𝓔 C ∧ sol 𝒲 𝓔 C (b p) (u p) = ψ p := by
  have hr0 : (r : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hr1 : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast hr
  obtain ⟨h1, x₁, hx₁, h2, ⟨A, hA⟩, h3⟩ := h0
  set e : P × X → Y := fun q => 𝓔 (b q.1, q.2) (u q.1) with he
  have hx₁' : x₁ ∈ C := interior_subset hx₁
  have hd : ∀ x ∈ C, ContDiffAt ℝ r e (p₀, x) := fun x hx => h.contDiffAt hr (hf.addVar x) (h1 x hx)
  have hd1 := hd x₁ hx₁'
  have hpart : (fderiv ℝ e (p₀, x₁)).comp (ContinuousLinearMap.inr ℝ P X) = A := by
    have a1 : HasFDerivAt (fun x => e (p₀, x)) ((fderiv ℝ e (p₀, x₁)).comp (ContinuousLinearMap.inr ℝ P X)) x₁ :=
      (hd1.differentiableAt hr0).hasFDerivAt.comp x₁ (hasFDerivAt_prodMk_right p₀ x₁)
    exact a1.unique hA
  have hinv : ((fderiv ℝ e (p₀, x₁)).comp (ContinuousLinearMap.inr ℝ P X)).IsInvertible := ⟨A, hpart.symm⟩
  set ψ := hd1.implicitFunction hr0 hinv with hψ
  have hψd : ContDiffAt ℝ r ψ p₀ := hd1.contDiffAt_implicitFunction hr0 hinv
  have hψ0 : ψ p₀ = x₁ := hd1.implicitFunction_apply_self hr0 hinv
  have he0 : e (p₀, x₁) = 0 := h2
  have k1 : ∀ᶠ v in 𝓝 (p₀, x₁), e v = 0 ↔ ψ v.1 = v.2 := by
    have a1 := hd1.eventually_apply_eq_iff_implicitFunction hr0 hinv
    rw [he0] at a1; exact a1
  have k2 : ∀ᶠ p in 𝓝 p₀, e (p, ψ p) = 0 := by
    have a1 := hd1.eventually_apply_implicitFunction hr0 hinv
    rw [he0] at a1; exact a1
  have hψc : Tendsto (fun p => (p, ψ p)) (𝓝 p₀) (𝓝 (p₀, x₁)) := by
    have a1 : ContinuousAt (fun p => (p, ψ p)) p₀ := continuousAt_id.prodMk hψd.continuousAt
    rw [ContinuousAt, hψ0] at a1; exact a1
  have k3 : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ C, ((b p, x), u p) ∈ 𝒲 :=
    hC.eventually_forall_of_forall_eventually (P := fun p x => ((b p, x), u p) ∈ 𝒲) fun x hx => h.dom.isOpen ((hf.of_le hr).addVar x) (h1 x hx)
  have k4 : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ C, e (p, x) = 0 → x = ψ p := by
    refine hC.eventually_forall_of_forall_eventually (P := fun p x => e (p, x) = 0 → x = ψ p) fun x hx => ?_
    by_cases hxx : x = x₁
    · subst hxx
      exact k1.mono fun v hv h' => (hv.1 h').symm
    · have a1 : e (p₀, x) ≠ 0 := fun h' => hxx (h3 x hx h')
      exact ((hd x hx).continuousAt.eventually_ne a1).mono fun v hv h' => absurd h' hv
  have k5 : ∀ᶠ v in 𝓝 (p₀, x₁), ∃ A : X ≃L[ℝ] Y, HasFDerivAt (fun x => e (v.1, x)) (A : X →L[ℝ] Y) v.2 := by
    have a1 : ContinuousAt (fun v => (fderiv ℝ e v).comp (ContinuousLinearMap.inr ℝ P X)) (p₀, x₁) :=
      ((hd1.fderiv_right (m := 0) (by simpa using hr1)).continuousAt).clm_comp continuousAt_const
    have a2 : range ((↑) : (X ≃L[ℝ] Y) → X →L[ℝ] Y) ∈ 𝓝 ((fderiv ℝ e (p₀, x₁)).comp (ContinuousLinearMap.inr ℝ P X)) := by rw [hpart]; exact ContinuousLinearEquiv.nhds A
    filter_upwards [a1.eventually a2, (hd1.of_le hr1).eventually (by simp)] with v ⟨A', hA'⟩ b2
    refine ⟨A', ?_⟩
    rw [hA']
    have b3 : HasFDerivAt e (fderiv ℝ e v) (v.1, v.2) := (b2.differentiableAt one_ne_zero).hasFDerivAt
    exact b3.comp v.2 (hasFDerivAt_prodMk_right v.1 v.2)
  refine ⟨ψ, hψd, ?_⟩
  have k6 : ∀ᶠ p in 𝓝 p₀, ψ p ∈ interior C := (hψ0 ▸ hψd.continuousAt : Tendsto ψ (𝓝 p₀) (𝓝 x₁)).eventually (isOpen_interior.mem_nhds hx₁)
  filter_upwards [k2, k3, k4, k6, hψc.eventually k5] with p b2 b3 b4 b6 b5
  have b7 : (b p, u p) ∈ solSet 𝒲 𝓔 C := ⟨b3, ψ p, b6, b2, b5, b4⟩
  exact ⟨b7, eq_sol b7 (interior_subset b6) b2⟩

/-- **The solutions of an equation `𝓔((b, x), u) = 0`**: the solution `ξ(b, u)` is again smooth on every level, on the domain where it is unique in the compact set `C` and non-degenerate. -/
theorem levelSmoothOn_sol (h : LevelSmoothOn K 𝒲 𝓔) (hC : IsCompact C) : LevelSmoothOn K (solSet 𝒲 𝓔 C) (sol 𝒲 𝓔 C) where
  dom := ⟨fun hf h0 => (exists_solFam h hC le_rfl hf h0).choose_spec.2.mono fun _ hp => hp.1, fun h0 he => solSet_congr h h0 he⟩
  contDiffAt hr _ _ _ hf h0 := by
    obtain ⟨ψ, h1, h2⟩ := exists_solFam h hC hr hf h0
    exact h1.congr_of_eventuallyEq (h2.mono fun p hp => hp.2)
  eq_of_eqOn {b u u'} h0 he := by
    obtain ⟨h1, h2, -, -⟩ := sol_spec h0
    exact (eq_sol (solSet_congr h h0 he) (interior_subset h1) ((h.eq_of_eqOn (h0.1 _ (interior_subset h1)) he).symm.trans h2)).symm

/-- **Isolated solutions**: if `x₀` solves the equation at `(b₀, u₀)` and the derivative there is invertible, then `(b₀, u₀) ∈ solSet` for all small balls `C` around `x₀`. -/
theorem eventually_mem_solSet (h : LevelSmoothOn K 𝒲 𝓔) {b₀ : B} {u₀ : S → M} {x₀ : X} (hu : ∀ x ∈ K, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, M) 1 u₀ x) (hm : ((b₀, x₀), u₀) ∈ 𝒲)
    (h0 : 𝓔 (b₀, x₀) u₀ = 0) {A : X ≃L[ℝ] Y} (hA : HasFDerivAt (fun x => 𝓔 (b₀, x) u₀) (A : X →L[ℝ] Y) x₀) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (b₀, u₀) ∈ solSet 𝒲 𝓔 (closedBall x₀ ε) ∧ sol 𝒲 𝓔 (closedBall x₀ ε) b₀ u₀ = x₀ := by
  have hf : IsFam K 1 (fun x : X => (b₀, x)) (fun _ => u₀) x₀ :=
    ⟨contDiffAt_const.prodMk contDiffAt_id, fun x hx => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := u₀) (x₀, x) (hu x hx) contMDiffAt_snd⟩
  have h1 : ∀ᶠ x in 𝓝 x₀, ((b₀, x), u₀) ∈ 𝒲 := h.dom.isOpen hf hm
  have h2 : ∀ᶠ x in 𝓝 x₀, 𝓔 (b₀, x) u₀ = 0 → x = x₀ := by
    have a1 := (h.contDiffAt le_rfl hf hm).hasStrictFDerivAt (by simp)
    rw [(show HasFDerivAt (fun x => 𝓔 (b₀, x) u₀) _ x₀ from hA).fderiv] at a1
    have a2 := (a1.toOpenPartialHomeomorph (f := fun x => 𝓔 (b₀, x) u₀) (f' := A)).open_source.mem_nhds a1.mem_toOpenPartialHomeomorph_source
    filter_upwards [a2] with x hx hx0
    exact (a1.toOpenPartialHomeomorph (f := fun x => 𝓔 (b₀, x) u₀) (f' := A)).injOn hx a1.mem_toOpenPartialHomeomorph_source (hx0.trans h0.symm)
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  filter_upwards [Ioo_mem_nhdsGT hρ] with ε hε
  have h4 : closedBall x₀ ε ⊆ ball x₀ ρ := closedBall_subset_ball hε.2
  have h5 : (b₀, u₀) ∈ solSet 𝒲 𝓔 (closedBall x₀ ε) :=
    ⟨fun x hx => (h3 x (h4 hx)).1, x₀, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds x₀ hε.1), h0, ⟨A, hA⟩, fun x hx hx0 => (h3 x (h4 hx)).2 hx0⟩
  exact ⟨h5, eq_sol h5 (mem_closedBall_self hε.1.le) h0⟩

end Solutions

/-! ## 7. Fixed points -/

section FixedPoints

variable {K : Set S} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {C : Set X} {𝒲 : Set ((B × X) × (S → M))} {W : B × X → (S → M) → X}

/-- **The equation `x = W((b, x), u)`** has exactly one solution in a compact convex set `C`, and it is non-degenerate, if `W((b, ·), u)` maps `C` to its interior and `|∂_x W| ≤ 1/2` on `C`. -/
theorem mem_solSet_of_contraction (hC : IsCompact C) (hc : Convex ℝ C) (hne : C.Nonempty) {b : B} {u : S → M} (hm : ∀ x ∈ C, ((b, x), u) ∈ 𝒲)
    (hW : ∀ x ∈ C, W (b, x) u ∈ interior C) {W' : X → X →L[ℝ] X} (hd : ∀ x ∈ C, HasFDerivAt (fun x => W (b, x) u) (W' x) x) (hb : ∀ x ∈ C, ‖W' x‖ ≤ 1 / 2) :
    (b, u) ∈ solSet 𝒲 (fun q u => q.2 - W q u) C := by
  have h1 : LipschitzOnWith (1 / 2) (fun x => W (b, x) u) C :=
    hc.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (fun x hx => (hd x hx).hasFDerivWithinAt) fun x hx => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]; simpa using hb x hx
  have h2 : MapsTo (fun x => W (b, x) u) C C := fun x hx => interior_subset (hW x hx)
  have huniq : ∀ x ∈ C, ∀ y ∈ C, x - W (b, x) u = 0 → y - W (b, y) u = 0 → x = y := fun x hx y hy ex ey => by
    have a1 := h1.dist_le_mul x hx y hy
    rw [← sub_eq_zero.1 ex, ← sub_eq_zero.1 ey] at a1
    have a2 : (((1 / 2 : NNReal) : ℝ)) = 1 / 2 := by push_cast; rfl
    rw [a2] at a1
    exact dist_le_zero.1 (by linarith [dist_nonneg (x := x) (y := y)])
  obtain ⟨x₀, hx₀⟩ := hne
  have h3 : ContractingWith (1 / 2) (h2.restrict (fun x => W (b, x) u) C C) :=
    ⟨by rw [← NNReal.coe_lt_coe]; push_cast; norm_num, h1.mapsToRestrict h2⟩
  obtain ⟨y, hy, hy0, -⟩ := h3.exists_fixedPoint' hC.isComplete h2 hx₀ (edist_ne_top _ _)
  have hy1 : W (b, y) u = y := hy0
  have hlt : ‖W' y‖ < 1 := (hb y hy).trans_lt (by norm_num)
  let A : X ≃L[ℝ] X := ContinuousLinearEquiv.ofUnit (Units.oneSub (W' y) hlt)
  have hA : (A : X →L[ℝ] X) = ContinuousLinearMap.id ℝ X - W' y := by ext x; rfl
  refine ⟨hm, y, hy1 ▸ hW y hy, sub_eq_zero.2 hy1.symm, ⟨A, ?_⟩, fun x' hx' h' => huniq x' hx' y hy h' (sub_eq_zero.2 hy1.symm)⟩
  rw [hA]
  exact (hasFDerivAt_id y).sub (hd y hy)

/-- **The fixed point is smooth on every level.** -/
theorem levelSmoothOn_fix (h : LevelSmoothOn K 𝒲 W) (hC : IsCompact C) : LevelSmoothOn K (solSet 𝒲 (fun q u => q.2 - W q u) C) (sol 𝒲 (fun q u => q.2 - W q u) C) :=
  levelSmoothOn_sol (LevelSmoothOn.sub (F := fun q _ => q.2)
    ((levelSmoothOn_param (K := K) isOpen_univ (f := fun q : B × X => q.2) contDiffOn_snd).mono h.dom fun _ _ => mem_univ _) h) hC

end FixedPoints

/-! ## 8. Smoothness in the sc-calculus -/

section Sc

variable {K : Set S} {𝒰 : Set (B × (S → M))} [FiniteDimensional ℝ V] {F : B → (S → M) → V}

/-- **A function which is smooth on every level is sc-smooth**: let `b(z)`, `u(z)` be parameters and maps which depend on a point `z` of an open set of an sc-Banach space, of class `C^{l+1}` on the
level `l`.  Then `z ↦ F(b(z), u(z))` is sc-smooth. -/
theorem LevelSmoothOn.isScSmooth (h : LevelSmoothOn K 𝒰 F) {G : ScBanach} {U : Set (G 0)} (hU : IsScDomain G U) {b : G 0 → B} {u : G 0 → S → M}
    (hf : ∀ (l : ℕ) (z : G l), G.toBase l z ∈ U → IsFam K (l + 1) (fun z => b (G.toBase l z)) (fun z => u (G.toBase l z)) z) (hm : ∀ z ∈ U, (b z, u z) ∈ 𝒰) :
    IsScSmooth (E := G) (F := ScBanach.const V) U fun z => F (b z) (u z) :=
  IsScSmooth.of_contDiffOn_levels_finiteDimensional_text hU fun l z hz => by
    have h1 := h.contDiffAt (Nat.le_add_left 1 l) (hf l z hz) (hm _ hz)
    rw [Nat.cast_add, Nat.cast_one] at h1
    exact h1.contDiffWithinAt

end Sc

end SFT.Perturbation
