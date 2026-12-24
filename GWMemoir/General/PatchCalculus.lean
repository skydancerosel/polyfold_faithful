import GWMemoir.General.FormSpace
import GWMemoir.General.CylinderSolution

/-!
# Patches of a nodal surface and the cylinder

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3 (pp. 105–117).  For the
local analysis of the linearized Cauchy–Riemann operator every point of the surface, nodal or not,
is treated in the same way: a *patch* is a holomorphic coordinate `κ` whose zero is a nodal point,
if it is in its domain, and which has no zero at all if there is no nodal point in the domain.  The
points of the patch other than the nodal point are written `κ⁻¹(e^{-2π(s+it)})`, and a function
supported in the patch becomes a function on the whole cylinder `ℝ × S¹`.

* `Patch u`: a patch with a chart of `Q` over it.  `Patch.pt p = κ⁻¹(e^{-2π(s+it)})`,
  `Patch.coord y`: the coordinates `(s, t)` of a point.
* `Patch.PtAt k δ f y`: the class `H^k_loc` at `y` off the nodes, the class `(k, δ)` at a nodal
  point; `Patch.PtAt.mul`, **`Patch.PtAt.mul_zero`** (a smooth matrix which vanishes at the nodal
  point raises the weight by `2π`), `Patch.PtAt.of_smooth`.
* `Patch.pull f`: the function on the cylinder; **`Patch.cylClass_pull`**: a function of class
  `(k, δ)` with compact support in the patch gives an element of `H^{k,δ}(ℝ × S¹)`.
* `HalfClass k δ h`, `Patch.push h`, **`Patch.ptAt_push`**: the converse passage.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas P1soHolChart

/-! ## 1. The polar coordinates of a complex number -/

/-- A pair `(s, t)` with `e^{-2π(s+it)} = z`, for `z ≠ 0`. -/
def polInv (z : ℂ) : ℝ × ℝ := open Classical in
  if h : z ≠ 0 then (exists_expPolar_eq h).choose else 0

lemma expPolar_polInv {z : ℂ} (hz : z ≠ 0) : expPolar (polInv z) = z := by
  rw [polInv, dif_pos hz]; exact (exists_expPolar_eq hz).choose_spec.1

lemma per_int {V : Type*} {f : ℝ × ℝ → V} (hf : ∀ s t, f (s, t + 1) = f (s, t)) (s t : ℝ)
    (n : ℤ) : f (s, t + n) = f (s, t) := by
  have h1 : Function.Periodic (fun t => f (s, t)) 1 := fun t => hf s t
  simpa only [mul_one] using h1.int_mul n t

lemma per_polInv {V : Type*} {f : ℝ × ℝ → V} (hf : ∀ s t, f (s, t + 1) = f (s, t)) (p : ℝ × ℝ) :
    f (polInv (expPolar p)) = f p := by
  obtain ⟨h1, n, h2⟩ := expPolar_injOn (expPolar_polInv (expPolar_ne_zero p))
  have : polInv (expPolar p) = (p.1, p.2 + n) := Prod.ext h1 h2
  rw [this, per_int hf]

lemma expPolar_lt {R : ℝ} (hR : 0 < R) : ∃ s₀ : ℝ, ∀ p : ℝ × ℝ, p.1 ≤ s₀ → R < ‖expPolar p‖ := by
  refine ⟨-Real.log R / (2 * π) - 1, fun p hp => ?_⟩
  have h2 : (0 : ℝ) < 2 * π := by positivity
  rw [norm_expPolar, ← Real.log_lt_iff_lt_exp hR]
  have h3 : p.1 < -Real.log R / (2 * π) := by linarith
  rw [lt_div_iff₀ h2] at h3
  linarith

/-! ## 2. Patches -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

variable (E) in
/-- **A patch**: a holomorphic coordinate which vanishes exactly at the nodal point in its domain,
if there is one, and a chart of `Q` over its domain. -/
structure Patch (u : X.S → Q) where
  /-- The holomorphic coordinate. -/
  κ : OpenPartialHomeomorph X.S ℂ
  hol : P1soHolChart X κ
  /-- The chart of `Q`. -/
  ψ : OpenPartialHomeomorph Q E
  mem : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q
  image : ∀ y ∈ κ.source, u y ∈ ψ.source
  node : ∀ y ∈ κ.source, κ y = 0 ↔ y ∈ nodalPts X

namespace Patch

variable (a : Patch E u) {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {k : ℕ} {δ : ℝ}

/-- The point with polar coordinates `(s, t)`. -/
def pt (p : ℝ × ℝ) : X.S := a.κ.symm (expPolar p)

/-- The polar coordinates of a point. -/
def coord (y : X.S) : ℝ × ℝ := polInv (a.κ y)

/-- The part of the cylinder over the patch. -/
def dom : Set (ℝ × ℝ) := expPolar ⁻¹' a.κ.target

lemma isOpen_dom : IsOpen a.dom := a.κ.open_target.preimage continuous_expPolar

variable {a}

lemma pt_mem {p : ℝ × ℝ} (hp : p ∈ a.dom) : a.pt p ∈ a.κ.source := a.κ.map_target hp

lemma κ_pt {p : ℝ × ℝ} (hp : p ∈ a.dom) : a.κ (a.pt p) = expPolar p := a.κ.right_inv hp

lemma pt_off {p : ℝ × ℝ} (hp : p ∈ a.dom) : a.pt p ∉ nodalPts X := fun h =>
  expPolar_ne_zero p (by rw [← κ_pt hp, (a.node _ (pt_mem hp)).2 h])

lemma ne_zero {y : X.S} (hy : y ∈ a.κ.source) (hyn : y ∉ nodalPts X) : a.κ y ≠ 0 := fun h =>
  hyn ((a.node y hy).1 h)

lemma expPolar_coord {y : X.S} (hy : y ∈ a.κ.source) (hyn : y ∉ nodalPts X) :
    expPolar (a.coord y) = a.κ y := expPolar_polInv (ne_zero hy hyn)

lemma coord_mem {y : X.S} (hy : y ∈ a.κ.source) (hyn : y ∉ nodalPts X) : a.coord y ∈ a.dom := by
  change expPolar (a.coord y) ∈ a.κ.target
  rw [expPolar_coord hy hyn]; exact a.κ.map_source hy

lemma pt_coord {y : X.S} (hy : y ∈ a.κ.source) (hyn : y ∉ nodalPts X) : a.pt (a.coord y) = y := by
  rw [pt, expPolar_coord hy hyn, a.κ.left_inv hy]

lemma pt_per (s t : ℝ) : a.pt (s, t + 1) = a.pt (s, t) := by rw [pt, expPolar_add_one]; rfl

lemma dom_per {s t : ℝ} : (s, t + 1) ∈ a.dom ↔ (s, t) ∈ a.dom := by
  simp only [dom, mem_preimage, expPolar_add_one]

lemma continuousAt_pt {p : ℝ × ℝ} (hp : p ∈ a.dom) : ContinuousAt a.pt p :=
  ContinuousAt.comp (g := a.κ.symm) (a.κ.continuousAt_symm hp) continuous_expPolar.continuousAt

lemma coord_pt {V : Type*} {f : ℝ × ℝ → V} (hf : ∀ s t, f (s, t + 1) = f (s, t)) {p : ℝ × ℝ}
    (hp : p ∈ a.dom) : f (a.coord (a.pt p)) = f p := by
  rw [coord, κ_pt hp, per_polInv hf]

/-- For large `s`, near the nodal point. -/
lemma eventually_pt {x : X.S} (hx : x ∈ a.κ.source) (hxn : x ∈ nodalPts X) {P : X.S → Prop}
    (h : ∀ᶠ y in 𝓝[≠] x, P y) : ∃ s₁ : ℝ, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → p ∈ a.dom ∧ P (a.pt p) :=
  eventually_polar_near hx ((a.node x hx).2 hxn) h

lemma nodal_unique {x y : X.S} (hx : x ∈ a.κ.source) (hxn : x ∈ nodalPts X)
    (hy : y ∈ a.κ.source) (hyn : y ∈ nodalPts X) : x = y :=
  a.κ.injOn hx hy (((a.node x hx).2 hxn).trans ((a.node y hy).2 hyn).symm)

/-! ## 3. The class at a point -/

variable (a) in
/-- **The class at a point of the patch**: `H^k_loc` off the nodes, and `(k, δ)` in the polar
coordinates of the patch at a nodal point (with the limit `0`). -/
def PtAt (k : ℕ) (δ : ℝ) (f : X.S → V) (y : X.S) : Prop :=
  (y ∉ nodalPts X → SobInvHloc k f y) ∧ (y ∈ nodalPts X → P1WiEnd k δ fun p => f (a.pt p))

namespace PtAt

variable {f g : X.S → V} {y : X.S}

lemma congr (hy : y ∈ a.κ.source) (h : a.PtAt k δ f y) (hfg : ∀ᶠ z in 𝓝 y, z ∉ nodalPts X →
    f z = g z) : a.PtAt k δ g y := by
  refine ⟨fun hyn => sobInvHloc_congr (h.1 hyn) ?_, fun hyn => ?_⟩
  · filter_upwards [hfg, eventually_off hyn] with z h1 h2 using h1 h2
  · obtain ⟨s₁, hs₁⟩ := eventually_pt (a := a) hy hyn (hfg.filter_mono nhdsWithin_le_nhds)
    exact (h.2 hyn).congr (s₁ := s₁) fun p hp => (hs₁ p hp).2 (pt_off (hs₁ p hp).1)

lemma zero (hδ : 0 ≤ δ) : a.PtAt k δ (fun _ => (0 : V)) y := by
  refine ⟨fun _ => LocClassConst, fun _ => (CylClass.zero hδ).end_⟩
where
  LocClassConst : SobInvHloc k (fun _ : X.S => (0 : V)) y := sobInvAt_const _ 0 _

lemma add (hf : a.PtAt k δ f y) (hg : a.PtAt k δ g y) : a.PtAt k δ (fun z => f z + g z) y :=
  ⟨fun hy => SobInvAt.add (hf.1 hy) (hg.1 hy), fun hy => (hf.2 hy).add (hg.2 hy)⟩

lemma mono {k' : ℕ} {δ' : ℝ} (hf : a.PtAt k δ f y) (hk : k' ≤ k) (h0 : 0 ≤ δ') (hδ : δ' ≤ δ) :
    a.PtAt k' δ' f y := by
  refine ⟨fun hy => ?_, fun hy => endClass_weight h0 hδ ((hf.2 hy).mono hk)⟩
  refine ⟨(hf.1 hy).1, (hf.1 hy).2.mono fun ε h ℓ => ?_⟩
  obtain ⟨b, hb⟩ := h ℓ
  exact ⟨inclL le_rfl le_rfl hk le_rfl b, hb⟩

/-- Smooth families of linear maps act on the class. -/
theorem mul (hy : y ∈ a.κ.source) {M : X.S → V →L[ℝ] W} (hM : SmoothNear M y)
    (hf : a.PtAt k δ f y) : a.PtAt k δ (fun z => M z (f z)) y :=
  ⟨fun hyn => sobInvHloc_mul hM (hf.1 hyn), fun hyn =>
    endClass_mul_surf a.hol hy ((a.node y hy).2 hyn) hM (hf.2 hyn)⟩

/-- **A smooth family of linear maps which vanishes at the nodal point raises the weight.** -/
theorem mul_zero (hy : y ∈ a.κ.source) {M : X.S → V →L[ℝ] W} (hM : SmoothNear M y)
    (hM0 : y ∈ nodalPts X → M y = 0) (hf : a.PtAt k δ f y) :
    a.PtAt k (δ + 2 * π) (fun z => M z (f z)) y := by
  refine ⟨fun hyn => sobInvHloc_mul hM (hf.1 hyn), fun hyn => ?_⟩
  have h0 := (a.node y hy).2 hyn
  have h1 := hM.read a.hol hy
  rw [h0] at h1
  refine endClass_mul_zero (A := fun z => M (a.κ.symm z)) h1 ?_ (hf.2 hyn)
  rw [← h0, a.κ.left_inv hy, hM0 hyn]

/-- Smooth functions which vanish at the nodal point. -/
theorem of_smooth (hy : y ∈ a.κ.source) (hf : SmoothNear f y) (hf0 : y ∈ nodalPts X → f y = 0)
    (hδ : 0 ≤ δ) (hδ' : δ < 2 * π) : a.PtAt k δ f y := by
  refine ⟨fun _ => ?_, fun hyn =>
    endClass_smooth_surf a.hol hy ((a.node y hy).2 hyn) hf (hf0 hyn) hδ hδ'⟩
  rw [sobInvHloc_iff_chart sobInv_Lℂ a.κ a.hol.smooth a.hol.smooth_symm hy]
  exact p1wi_smooth (hf.read a.hol hy)

end PtAt

/-! ## 4. Functions with compact support in the patch, on the cylinder -/

variable (a) in
/-- `f` in the polar coordinates of the patch, `0` outside. -/
def pull (f : X.S → V) (p : ℝ × ℝ) : V := open Classical in if p ∈ a.dom then f (a.pt p) else 0

lemma pull_of_mem {f : X.S → V} {p : ℝ × ℝ} (hp : p ∈ a.dom) : a.pull f p = f (a.pt p) :=
  if_pos hp

lemma pull_of_notMem {f : X.S → V} {p : ℝ × ℝ} (hp : p ∉ a.dom) : a.pull f p = 0 := if_neg hp

lemma pull_per (f : X.S → V) (s t : ℝ) : a.pull f (s, t + 1) = a.pull f (s, t) := by
  by_cases h : (s, t) ∈ a.dom
  · rw [pull_of_mem h, pull_of_mem (dom_per.2 h), pt_per]
  · rw [pull_of_notMem h, pull_of_notMem fun h' => h (dom_per.1 h')]

lemma pull_eventuallyEq {f : X.S → V} {p : ℝ × ℝ} (hp : p ∈ a.dom) :
    a.pull f =ᶠ[𝓝 p] fun q => f (a.pt q) := by
  filter_upwards [a.isOpen_dom.mem_nhds hp] with q hq using pull_of_mem hq

section Pull

variable {f : X.S → V} {K : Set X.S}

/-- Outside of the image of `K` the function vanishes. -/
lemma pull_eq_zero (hf : ∀ y ∉ K, f y = 0) {p : ℝ × ℝ} (hp : expPolar p ∉ a.κ '' K) :
    a.pull f p = 0 := by
  by_cases h : p ∈ a.dom
  · rw [pull_of_mem h]
    exact hf _ fun hK => hp ⟨_, hK, κ_pt h⟩
  · exact pull_of_notMem h

lemma isCompact_image (hK : IsCompact K) (hKs : K ⊆ a.κ.source) : IsCompact (a.κ '' K) :=
  hK.image_of_continuousOn (a.κ.continuousOn.mono hKs)

/-- The function vanishes near the points which are not in the patch. -/
lemma pull_eventually_zero (hK : IsCompact K) (hKs : K ⊆ a.κ.source) (hf : ∀ y ∉ K, f y = 0)
    {p : ℝ × ℝ} (hp : p ∉ a.dom) : a.pull f =ᶠ[𝓝 p] fun _ => 0 := by
  have h1 : expPolar p ∉ a.κ '' K := by
    rintro ⟨y, hy, he⟩
    exact hp (show expPolar p ∈ a.κ.target from he ▸ a.κ.map_source (hKs hy))
  filter_upwards [continuous_expPolar.continuousAt.preimage_mem_nhds
    ((isCompact_image hK hKs).isClosed.isOpen_compl.mem_nhds h1)] with q hq
  exact pull_eq_zero hf hq

/-- **A function of class `(k, δ)` with compact support in the patch** is of class `H^{k,δ}` on the
cylinder. -/
theorem cylClass_pull (hK : IsCompact K) (hKs : K ⊆ a.κ.source) (hf : ∀ y ∉ K, f y = 0)
    (h : ∀ y ∈ a.κ.source, a.PtAt k δ f y) (hδ : 0 ≤ δ) : CylClass k δ (a.pull f) := by
  have hK' := isCompact_image hK hKs
  -- the local class
  have hloc : ∀ p, SobInvAt saGL k (a.pull f) p := fun p => by
    by_cases hp : p ∈ a.dom
    · have h1 := (hloc_iff_polar a.hol hp f).1 ((h _ (pt_mem hp)).1 (pt_off hp))
      exact h1.congr (pull_eventuallyEq hp).symm
    · exact (sobInvAt_const saGL (0 : V) p).congr (pull_eventually_zero hK hKs hf hp).symm
  -- the end `s → -∞`
  obtain ⟨R, hR0, hR⟩ := hK'.isBounded.exists_pos_norm_le
  obtain ⟨s₀, hs₀⟩ := expPolar_lt hR0
  have hz : ∀ p : ℝ × ℝ, p.1 ≤ s₀ → a.pull f p = 0 := fun p hp =>
    pull_eq_zero hf fun hm => absurd (hR _ hm) (not_le.2 (hs₀ p hp))
  -- the end `s → ∞`
  have hend : P1WiEnd k δ (a.pull f) := by
    by_cases hn : ∃ x ∈ a.κ.source, x ∈ nodalPts X
    · obtain ⟨x, hx, hxn⟩ := hn
      obtain ⟨s₁, hs₁⟩ := eventually_pt (a := a) hx hxn (P := fun _ => True)
        (Eventually.of_forall fun _ => trivial)
      exact ((h x hx).2 hxn).congr (s₁ := s₁) fun p hp => (pull_of_mem (hs₁ p hp).1).symm
    · push Not at hn
      have h0 : (0 : ℂ) ∉ a.κ '' K := by
        rintro ⟨y, hy, he⟩
        exact hn y (hKs hy) ((a.node y (hKs hy)).1 he)
      obtain ⟨s₁, hs₁⟩ := eventually_polar (hK'.isClosed.isOpen_compl.mem_nhds h0)
      exact (CylClass.zero hδ).end_.congr (s₁ := s₁) fun p hp => (pull_eq_zero hf (hs₁ p hp)).symm
  refine ⟨continuous_iff_continuousAt.2 fun p => (hloc p).1, pull_per f, fun ℓ => ?_⟩
  refine (cylH_glue (F := fun p => ℓ (a.pull f p)) (s₀ := s₀ - 1)
    (fun p _ => gwIsoIR_sobInvAt_clm (hloc p) ℓ) (fun s t _ => by simp only [pull_per])
    (hend.clm ℓ)).congr' fun p => ?_
  by_cases hp : p.1 ≤ s₀
  · simp only [hz p hp, map_zero, mul_zero]
  · push Not at hp
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

end Pull

/-! ## 5. From the cylinder to the patch -/

end Patch

section HalfClass

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {k : ℕ} {δ : ℝ} {h : ℝ × ℝ → V}

/-- A periodic function of class `H^k_loc`, and of class `H^{k,δ}` at the end `s → ∞`. -/
structure HalfClass (k : ℕ) (δ : ℝ) (h : ℝ × ℝ → V) : Prop where
  per : ∀ s t, h (s, t + 1) = h (s, t)
  loc : ∀ p, SobInvAt saGL k h p
  end_ : P1WiEnd k δ h

lemma CylClass.half (hh : CylClass k δ h) : HalfClass k δ h := ⟨hh.per, hh.loc, hh.end_⟩

lemma AsymClass.half {c : V} (hh : AsymClass k δ c h) : HalfClass k δ h :=
  ⟨AsymClass.per hh, AsymClass.loc hh, AsymClass.end_ hh⟩

end HalfClass

namespace Patch

variable {a : Patch E u} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {k : ℕ} {δ : ℝ}

/-- A function on the patch given in polar coordinates by a function of the class. -/
theorem ptAt_of_pt {f : X.S → V} {h : ℝ × ℝ → V} (hh : HalfClass k δ h)
    (hf : ∀ p ∈ a.dom, f (a.pt p) = h p) {y : X.S} (hy : y ∈ a.κ.source) : a.PtAt k δ f y := by
  refine ⟨fun hyn => ?_, fun hyn => ?_⟩
  · have hp := coord_mem hy hyn
    have h1 : SobInvAt saGL k (fun q => f (a.κ.symm (expPolar q))) (a.coord y) := by
      refine (hh.loc _).congr ?_
      filter_upwards [a.isOpen_dom.mem_nhds hp] with q hq using (hf q hq).symm
    have h2 := (hloc_iff_polar a.hol hp f).2 h1
    have h3 : a.κ.symm (expPolar (a.coord y)) = y := pt_coord hy hyn
    rwa [h3] at h2
  · obtain ⟨s₁, hs₁⟩ := eventually_pt (a := a) hy hyn (P := fun _ => True)
      (Eventually.of_forall fun _ => trivial)
    exact hh.end_.congr (s₁ := s₁) fun p hp => (hf p (hs₁ p hp).1).symm

variable (a) in
/-- A function on the cylinder as a function on the patch, `0` at the nodal point and outside. -/
def push (h : ℝ × ℝ → V) (y : X.S) : V := open Classical in
  if y ∈ a.κ.source ∧ y ∉ nodalPts X then h (a.coord y) else 0

lemma push_of_mem {h : ℝ × ℝ → V} {y : X.S} (hy : y ∈ a.κ.source) (hyn : y ∉ nodalPts X) :
    a.push h y = h (a.coord y) := if_pos ⟨hy, hyn⟩

lemma push_node {h : ℝ × ℝ → V} {y : X.S} (hyn : y ∈ nodalPts X) : a.push h y = 0 :=
  if_neg fun h => h.2 hyn

lemma push_pt {h : ℝ × ℝ → V} (hper : ∀ s t, h (s, t + 1) = h (s, t)) {p : ℝ × ℝ}
    (hp : p ∈ a.dom) : a.push h (a.pt p) = h p := by
  rw [push_of_mem (pt_mem hp) (pt_off hp), coord_pt hper hp]

theorem ptAt_push {h : ℝ × ℝ → V} (hh : HalfClass k δ h) {y : X.S} (hy : y ∈ a.κ.source) :
    a.PtAt k δ (a.push h) y := ptAt_of_pt hh (fun _ hp => push_pt hh.per hp) hy

lemma push_pull {f : X.S → V} {y : X.S} (hy : y ∈ a.κ.source) (hyn : y ∉ nodalPts X) :
    a.push (a.pull f) y = f y := by
  rw [push_of_mem hy hyn, pull_of_mem (coord_mem hy hyn), pt_coord hy hyn]

end Patch

end GWMemoir.General
