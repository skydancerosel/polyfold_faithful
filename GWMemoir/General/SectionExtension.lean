import GWMemoir.General.SectionOperators
import GWMemoir.GwIsoQOutScReg
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Sections from arbitrary tuples of local functions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 66 and §3.1.  A tuple of
functions on the discs and the necks of a holomorphic atlas (not necessarily the representatives of
one section) is put together to a section along `u` by a partition of unity.  This is a bounded
left inverse of the passage from a section to its representatives, and it maps tuples of smooth
functions with compact support to smooth sections which are constant, in the chart of `Q`, near the
nodal points.  It gives the density of the smooth sections (`SectionSpaceDense.lean`).

* `evH`: the point evaluation of the continuous representative, a bounded functional on
  `H^{3,δ}(ℝ × S¹)`; `evH_eq_of_ae`, `evH_toH`.
* `neckCut`: the smooth function `β(-log|z| / 2π)` on `ℂ`, equal to `1` near `0`.
* `HolAtlas.exists_partition`: a smooth partition of unity subordinate to the discs `|z| < √2` and
  the coordinate discs `|z| < 1` at the nodal points.
* `HolAtlas.glueSec ρ v`: the section `∑ᵢ ρᵢ vᵢ` of a tuple `v`;
  **`HolAtlas.glueSec_eq`**: `glueSec ρ v = η` if `v` represents `η`;
  **`HolAtlas.secClass_glueSec`**: tuples of level `n` give sections of class `(3 + n, δ_n)`;
  `HolAtlas.isMatching_glueSec`, `HolAtlas.continuous_glueSec`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

/-! ## 1. Point evaluations on the cylinder -/

section Eval

variable {d : ℝ} {hd : 0 ≤ d}

/-- The value at `p` of the continuous periodic representative of `a ∈ H^{3,δ}(ℝ × S¹)`. -/
def evH (p : ℝ × ℝ) : H 3 hd →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun a => gwIsoQ_repH (inclL hd hd (by norm_num : 2 ≤ 3) le_rfl a) p
      map_add' := fun a b => by rw [map_add, gwIsoQ_repH_add]; rfl
      map_smul' := fun c a => by rw [map_smul, gwIsoQ_repH_smul]; rfl } 3 fun a => by
    refine (gwIsoQ_repH_bound _ p).trans ?_
    gcongr
    exact norm_inclL_le hd hd _ le_rfl a

lemma continuous_evH (a : H 3 hd) : Continuous fun p => evH p a := gwIsoQ_repH_continuous _

lemma evH_per (a : H 3 hd) (s t : ℝ) : evH (s, t + 1) a = evH (s, t) a := gwIsoQ_repH_per _ s t

lemma evH_ae (a : H 3 hd) : (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => evH p a :=
  gwIsoQ_repH_ae (inclL hd hd (by norm_num : 2 ≤ 3) le_rfl a)

lemma evH_perInt (a : H 3 hd) (s t : ℝ) (n : ℤ) : evH (s, t + n) a = evH (s, t) a := by
  have h1 : Function.Periodic (fun t => evH (s, t) a) 1 := fun t => evH_per a s t
  simpa only [mul_one] using h1.int_mul n t

/-- The value depends on `e^{-2π(s+it)}` only. -/
lemma evH_congr (a : H 3 hd) {p q : ℝ × ℝ} (h : expPolar p = expPolar q) : evH p a = evH q a := by
  obtain ⟨h1, n, h2⟩ := expPolar_injOn h
  have h3 : p = (q.1, q.2 + n) := Prod.ext h1 h2
  rw [h3, evH_perInt]

/-- The continuous representative on an open subset of the strip. -/
lemma evH_eq_of_ae (a : H 3 hd) {h : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUs : U ⊆ univ ×ˢ Ioo 0 1) (hh : ContinuousOn h U)
    (ha : (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] h) {p : ℝ × ℝ} (hp : p ∈ U) : evH p a = h p := by
  have h1 := abs_le_of_ae_eq_three (0 : H 3 hd) hU hUs
    ((continuous_evH a).continuousOn.sub hh) (by
      filter_upwards [val_zero_ae (k := 3) (hd := hd), evH_ae a, ha] with q h1 h2 h3
      rw [h1, Pi.sub_apply, ← h2, h3, sub_self]; rfl) p hp
  rw [norm_zero, mul_zero, Pi.sub_apply] at h1
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)

/-- The continuous representative on a half-cylinder. -/
lemma evH_eq_of_ae_half (a : H 3 hd) {h : ℝ × ℝ → ℝ} {s₀ : ℝ}
    (hh : ContinuousOn h (Ioi s₀ ×ˢ univ)) (hper : ∀ s t, h (s, t + 1) = h (s, t))
    (ha : (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] h) {p : ℝ × ℝ} (hp : s₀ < p.1) : evH p a = h p := by
  have h1 := abs_le_of_ae_eq_half (0 : H 3 hd) (h := fun q => evH q a - h q) (a := s₀)
    ((continuous_evH a).continuousOn.sub hh) (fun s t => by rw [evH_per, hper]) (by
      filter_upwards [val_zero_ae (k := 3) (hd := hd), evH_ae a, ha] with q h1 h2 h3
      rw [h1, ← h2, h3, sub_self]; rfl) hp
  rw [norm_zero, mul_zero] at h1
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)

lemma evH_toH {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (p : ℝ × ℝ) : evH p (toH 3 hd hφ) = φ p := by
  have h1 : (H.val (toH 3 hd hφ) : ℝ × ℝ → ℝ) =ᵐ[cyl] φ :=
    (MemLp.coeFn_toLp (hφ.memLp 2) : _ =ᵐ[cyl] φ)
  exact evH_eq_of_ae_half _ (s₀ := p.1 - 1) hφ.smooth.continuous.continuousOn hφ.periodic h1
    (by linarith)

/-- The representative of an element of a higher level is of class `H^k_loc`. -/
lemma sobInvAt_evH (a : H 3 hd) {k : ℕ} {d' : ℝ} {hd' : 0 ≤ d'} (b : H k hd')
    (hab : H.val a = H.val b) (p : ℝ × ℝ) : SobInvAt saGL k (fun q => evH q a) p :=
  gwIsoQOS_rep_sobInvAt b (continuous_evH a) (evH_per a) (by rw [← hab]; exact evH_ae a) p

/-- The class at the end of the half-cylinder of the representative. -/
lemma endClass_evH (a : H 3 hd) {k : ℕ} {d' : ℝ} {hd' : 0 ≤ d'} (b : H k hd')
    (hab : H.val a = H.val b) : EndClass k d' (fun q => evH q a) 0 := by
  refine ⟨0, fun p _ => ?_, fun s t _ => ?_, fun s _ ℓ => ?_⟩
  · simpa only [sub_zero] using (continuous_evH a).continuousAt
  · simp only [evH_per]
  · have h1 : P1WiH k d' fun q => evH q a := ⟨hd', b, by rw [← hab]; exact evH_ae a⟩
    refine ((h1.smul (ℓ 1)).cut s).congr' fun p => ?_
    have h2 : ℓ (evH p a) = evH p a * ℓ 1 := by
      conv_lhs => rw [← mul_one (evH p a), ← smul_eq_mul, map_smul, smul_eq_mul]
    simp only [sub_zero]
    rw [h2, mul_comm (ℓ 1)]

end Eval

/-! ## 2. The cut-off at a nodal point -/

/-- `β(-log|z| / 2π)`, that is `β(s)` at `z = e^{-2π(s+it)}`, and `1` for small `|z|`. -/
def neckCut (z : ℂ) : ℝ :=
  if z = 0 then 1 else Real.smoothTransition (-Real.log ‖z‖ / (2 * Real.pi))

lemma neckCut_expPolar (p : ℝ × ℝ) : neckCut (expPolar p) = Real.smoothTransition p.1 := by
  rw [neckCut, if_neg (expPolar_ne_zero p), norm_expPolar, Real.log_exp]
  congr 1
  have := Real.pi_pos
  field_simp

lemma neckCut_eq_one {z : ℂ} (hz : ‖z‖ ≤ Real.exp (-2 * Real.pi)) : neckCut z = 1 := by
  by_cases h : z = 0
  · rw [neckCut, if_pos h]
  · obtain ⟨p, hp, -⟩ := exists_expPolar_eq h
    rw [← hp, neckCut_expPolar]
    exact Real.smoothTransition.one_of_one_le (HolAtlas.le_of_norm_expPolar_le (T := 1)
      (by rw [hp]; simpa using hz))

lemma neckCut_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < neckCut z := by
  by_cases h : z = 0
  · rw [neckCut, if_pos h]; exact one_pos
  · obtain ⟨p, hp, -⟩ := exists_expPolar_eq h
    rw [← hp, neckCut_expPolar]
    exact Real.smoothTransition.pos_of_pos (HolAtlas.lt_of_norm_expPolar_lt (T := 0)
      (by rw [hp]; simpa using hz))

lemma contDiff_neckCut : ContDiff ℝ ∞ neckCut := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases h : z = 0
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    rw [h]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * Real.pi))] with w hw
    exact neckCut_eq_one (mem_ball_zero_iff.1 hw).le
  · have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => Real.smoothTransition
        (-Real.log ‖w‖ / (2 * Real.pi))) z :=
      Real.smoothTransition.contDiff.contDiffAt.comp z
        ((((contDiffAt_norm ℝ h).log (norm_ne_zero_iff.2 h)).neg).div_const _)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds h] with w hw
    rw [neckCut, if_neg hw]

/-- The function `e^{-2π(s+it)} ↦ w(s, t)` on `ℂ`, with the value `0` at `0`. -/
def neckVal {d : ℝ} {hd : 0 ≤ d} (a : H 3 hd) (z : ℂ) : ℝ :=
  if z = 0 then 0 else evH (-Real.log ‖z‖ / (2 * Real.pi), -Complex.arg z / (2 * Real.pi)) a

lemma expPolar_log {z : ℂ} (hz : z ≠ 0) :
    expPolar (-Real.log ‖z‖ / (2 * Real.pi), -Complex.arg z / (2 * Real.pi)) = z := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have e : -2 * Real.pi * (((-Real.log ‖z‖ / (2 * Real.pi) : ℝ) : ℂ) +
      ((-Complex.arg z / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = Complex.log z := by
    rw [Complex.log]
    push_cast
    field_simp
    ring
  rw [expPolar]
  simp only
  rw [e, Complex.exp_log hz]

lemma neckVal_expPolar {d : ℝ} {hd : 0 ≤ d} (a : H 3 hd) (p : ℝ × ℝ) :
    neckVal a (expPolar p) = evH p a := by
  rw [neckVal, if_neg (expPolar_ne_zero p)]
  exact evH_congr a (expPolar_log (expPolar_ne_zero p))

lemma neckVal_zero {d : ℝ} {hd : 0 ≤ d} (a : H 3 hd) : neckVal a 0 = 0 := if_pos rfl

/-! ## 3. The partition of unity -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

namespace HolAtlas

variable (A : HolAtlas (E := E) X u)

/-- The open sets `|z| < √2` of the discs and `|z| < 1` of the coordinate discs. -/
def coverU : A.ι ⊕ nodalPts X → Set X.S
  | Sum.inl i => (A.disc i).source ∩ A.disc i ⁻¹' Metric.ball 0 (√2)
  | Sum.inr x => (A.neck x).source ∩ A.neck x ⁻¹' Metric.ball 0 1

lemma isOpen_coverU : ∀ a, IsOpen (A.coverU a)
  | Sum.inl i => (A.disc i).isOpen_inter_preimage Metric.isOpen_ball
  | Sum.inr x => (A.neck x).isOpen_inter_preimage Metric.isOpen_ball

/-- **A smooth partition of unity** subordinate to the discs and the coordinate discs. -/
theorem exists_partition : ∃ ρ : SmoothPartitionOfUnity (A.ι ⊕ nodalPts X) 𝓘(ℝ, E2) X.S univ,
    ρ.IsSubordinate A.coverU := by
  refine SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2) isClosed_univ _ A.isOpen_coverU
    fun y _ => ?_
  rcases A.cover y with ⟨i, hi, hn⟩ | ⟨x, hx, hn⟩
  · refine mem_iUnion.2 ⟨Sum.inl i, hi, mem_ball_zero_iff.2 (hn.trans_lt ?_)⟩
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · refine mem_iUnion.2 ⟨Sum.inr x, hx, mem_ball_zero_iff.2 (hn.trans_lt ?_)⟩
    exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])

lemma discStrip_mem {i : A.ι} {y : X.S} (hy : y ∈ A.coverU (Sum.inl i)) :
    discStrip (A.disc i y) ∈ discD := by
  have h := norm_stripDisc_sq (discStrip (A.disc i y))
  rw [stripDisc_discStrip] at h
  have h1 : ‖A.disc i y‖ < √2 := mem_ball_zero_iff.1 hy.2
  have h2 : ‖A.disc i y‖ ^ 2 < 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [norm_nonneg (A.disc i y), Real.sqrt_nonneg 2]
  simp only [discD, mem_ofPred_eq]
  linarith

lemma mem_coverU_inr {x : nodalPts X} : x.1 ∈ A.coverU (Sum.inr x) :=
  ⟨A.neck_mem x, by rw [mem_preimage, A.neck_zero]; exact Metric.mem_ball_self one_pos⟩

lemma notMem_coverU {x : nodalPts X} (hA : A.IsSeparated) {a : A.ι ⊕ nodalPts X}
    (ha : a ≠ Sum.inr x) : x.1 ∉ A.coverU a := by
  rcases a with i | x'
  · exact fun h => Set.disjoint_left.1 (A.disc_avoid i) h.1 x.2
  · exact fun h => ha (by rw [hA x' x h.1])

/-- The cut-off of the representatives, as a function on `S`. -/
def cutF : A.ι ⊕ nodalPts X → X.S → ℝ
  | Sum.inl i => fun y => discCut (discStrip (A.disc i y))
  | Sum.inr x => fun y => neckCut (A.neck x y)

lemma cutF_pos : ∀ {a : A.ι ⊕ nodalPts X} {y : X.S}, y ∈ A.coverU a → 0 < A.cutF a y
  | Sum.inl _, _, hy => discCut_pos (A.discStrip_mem hy)
  | Sum.inr _, _, hy => neckCut_pos (mem_ball_zero_iff.1 hy.2)

lemma contMDiffAt_cutF : ∀ {a : A.ι ⊕ nodalPts X} {y : X.S}, y ∈ A.coverU a →
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (A.cutF a) y
  | Sum.inl i, y, hy => ((contDiff_discCut.comp contDiff_discStrip).contMDiff.contMDiffAt).comp y
      ((A.disc_hol i).smooth y hy.1)
  | Sum.inr x, y, hy => (contDiff_neckCut.contMDiff.contMDiffAt).comp y
      ((A.neck_hol x).smooth y hy.1)

variable (ρ : SmoothPartitionOfUnity (A.ι ⊕ nodalPts X) 𝓘(ℝ, E2) X.S univ)

/-- The coefficient `ρ / cut`. -/
def coef (a : A.ι ⊕ nodalPts X) (y : X.S) : ℝ := ρ a y / A.cutF a y

variable {A ρ}

lemma eventually_zero_of_notMem (a : A.ι ⊕ nodalPts X) {y : X.S} (hy : y ∉ tsupport (ρ a)) :
    ∀ᶠ z in 𝓝 y, ρ a z = 0 := by
  filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy] with z hz
  exact image_eq_zero_of_notMem_tsupport hz

lemma tsupport_coef (a : A.ι ⊕ nodalPts X) : tsupport (A.coef ρ a) ⊆ tsupport (ρ a) :=
  closure_mono fun y hy h => hy (by rw [coef, h, zero_div])

theorem contMDiff_coef (hρ : ρ.IsSubordinate A.coverU) (a : A.ι ⊕ nodalPts X) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (A.coef ρ a) := by
  intro y
  by_cases hy : y ∈ tsupport (ρ a)
  · have hyU := hρ a hy
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun z => ((A.cutF a z)⁻¹ : ℝ)) y := by
      have h2 : ContDiffAt ℝ ∞ (fun t : ℝ => t⁻¹) (A.cutF a y) :=
        contDiffAt_inv ℝ (A.cutF_pos hyU).ne'
      exact h2.contMDiffAt.comp y (A.contMDiffAt_cutF hyU)
    have h3 := ((ρ a).contMDiff.contMDiffAt (x := y)).mul h1
    exact h3
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_zero_of_notMem a hy] with z hz
    rw [coef, hz, zero_div]

/-! ## 4. The glued section -/

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The vector with the coordinates `c`. -/
def vecE : (Fin (finrank ℝ E) → ℝ) →L[ℝ] E :=
  ((nodeQH_L E).symm : (Fin (finrank ℝ E) → ℝ) →L[ℝ] E)

lemma vecE_eq (c : Fin (finrank ℝ E) → ℝ) : (vecE c : E) = ∑ k, c k • Module.finBasis ℝ E k :=
  (Module.finBasis ℝ E).equivFun_symm_apply c

lemma vecE_crd (w : E) : vecE (fun k => crd k w) = w := by rw [vecE_eq, crd_basis_sum]

/-- The function on the disc `i` with the coordinates of the block of `v`. -/
def discFun (v : (A.blocks δ h0 hmono) 0) (i : A.ι) (y : X.S) : E :=
  vecE fun k => evH (discStrip (A.disc i y)) (discBlock v i k)

/-- The asymptotic constant of `v` at the nodal point `x`. -/
def neckC (v : (A.blocks δ h0 hmono) 0) (x : nodalPts X) : E := vecE fun k => (neckBlock v x k).1

/-- The remainder on the coordinate disc of `x`. -/
def neckFun (v : (A.blocks δ h0 hmono) 0) (x : nodalPts X) (y : X.S) : E :=
  vecE fun k => neckVal (neckBlock v x k).2 (A.neck x y)

variable (ρ) in
/-- The contributions of the discs and necks to the glued section. -/
def glueTerm (v : (A.blocks δ h0 hmono) 0) : A.ι ⊕ nodalPts X → Section E X
  | Sum.inl i => fun y => A.coef ρ (Sum.inl i) y • rdInv (A.discQ i) (u y) (discFun v i y)
  | Sum.inr x => fun y => rdInv (A.neckQ x) (u y)
      (ρ (Sum.inr x) y • neckC v x + A.coef ρ (Sum.inr x) y • neckFun v x y)

variable (ρ) in
/-- **The section glued from a tuple of local functions.** -/
def glueSec (v : (A.blocks δ h0 hmono) 0) : Section E X := ∑ a, glueTerm ρ v a

lemma glueSec_apply (v : (A.blocks δ h0 hmono) 0) (y : X.S) :
    (glueSec ρ v y : E) = ∑ a, (glueTerm ρ v a y : E) := by
  rw [glueSec, Finset.sum_apply]

/-- The terms are linear in the tuple. -/
lemma glueTerm_add (v w : (A.blocks δ h0 hmono) 0) (a : A.ι ⊕ nodalPts X) :
    glueTerm ρ (v + w) a = glueTerm ρ v a + glueTerm ρ w a := by
  funext y
  rcases a with i | x
  · have h1 : discFun (v + w) i y = discFun v i y + discFun w i y := by
      simp only [discFun]; rw [← map_add]; congr 1; funext k
      exact map_add (evH _) (discBlock v i k) (discBlock w i k)
    simp only [glueTerm, h1, map_add, smul_add, Pi.add_apply]
  · have h1 : neckC (v + w) x = neckC v x + neckC w x := by
      simp only [neckC]; rw [← map_add]; rfl
    have h2 : neckFun (v + w) x y = neckFun v x y + neckFun w x y := by
      simp only [neckFun]; rw [← map_add]; congr 1; funext k
      simp only [neckVal, Pi.add_apply]
      split_ifs
      · rw [add_zero]
      · exact map_add (evH _) (neckBlock v x k).2 (neckBlock w x k).2
    simp only [glueTerm, h1, h2, map_add, smul_add, Pi.add_apply]
    abel

lemma glueTerm_smul (c : ℝ) (v : (A.blocks δ h0 hmono) 0) (a : A.ι ⊕ nodalPts X) :
    glueTerm ρ (c • v) a = c • glueTerm ρ v a := by
  funext y
  rcases a with i | x
  · have h1 : discFun (c • v) i y = c • discFun v i y := by
      simp only [discFun]; rw [← map_smul]; congr 1; funext k
      exact map_smul (evH _) c (discBlock v i k)
    simp only [glueTerm, h1, map_smul, Pi.smul_apply]
    rw [smul_comm]
  · have h1 : neckC (c • v) x = c • neckC v x := by
      simp only [neckC]; rw [← map_smul]; rfl
    have h2 : neckFun (c • v) x y = c • neckFun v x y := by
      simp only [neckFun]; rw [← map_smul]; congr 1; funext k
      simp only [neckVal, Pi.smul_apply]
      split_ifs
      · rw [smul_zero]
      · exact map_smul (evH _) c (neckBlock v x k).2
    simp only [glueTerm, h1, h2, Pi.smul_apply]
    rw [smul_comm _ c, smul_comm _ c, ← smul_add, map_smul]

variable (ρ δ h0 hmono) in
/-- The glued section, as a linear map. -/
def glueL : (A.blocks δ h0 hmono) 0 →ₗ[ℝ] Section E X where
  toFun := glueSec ρ
  map_add' v w := by simp only [glueSec, glueTerm_add, Finset.sum_add_distrib]
  map_smul' c v := by simp only [glueSec, glueTerm_smul, ← Finset.smul_sum, RingHom.id_apply]

/-- **The values of the glued section depend continuously on the tuple.** -/
theorem continuous_glueSec (y : X.S) :
    Continuous fun v : (A.blocks δ h0 hmono) 0 => (glueSec ρ v y : E) := by
  simp only [glueSec_apply]
  have hd : ∀ i k, Continuous fun v : (A.blocks δ h0 hmono) 0 => discBlock v i k := fun i k =>
    (continuous_apply (i, k)).comp continuous_fst
  have hn : ∀ x k, Continuous fun v : (A.blocks δ h0 hmono) 0 => neckBlock v x k := fun x k =>
    (continuous_apply (x, k)).comp continuous_snd
  refine continuous_finsetSum _ fun a _ => ?_
  rcases a with i | x
  · exact ((rdInv (A.discQ i) (u y)).continuous.comp (vecE.continuous.comp (continuous_pi fun k =>
      (evH _).continuous.comp (hd i k)))).const_smul _
  · refine (rdInv (A.neckQ x) (u y)).continuous.comp (((vecE.continuous.comp (continuous_pi
      fun k => continuous_fst.comp (hn x k))).const_smul _).add
      ((vecE.continuous.comp (continuous_pi fun k => ?_)).const_smul _))
    simp only [neckVal]
    split_ifs
    · exact continuous_const
    · exact (evH _).continuous.comp (continuous_snd.comp (hn x k))

/-! ## 5. The section of its representatives -/

/-- **The section glued from the representatives of `η` is `η`.** -/
theorem glueSec_eq (hu : Continuous u) (hρ : ρ.IsSubordinate A.coverU) {η : Section E X}
    (hc : IsContSection u η) {v : (A.blocks δ h0 hmono) 0} (hr : IsRep η v) :
    glueSec ρ v = η := by
  funext y
  have hterm : ∀ a, (glueTerm ρ v a y : E) = ρ a y • (η y : E) := by
    intro a
    by_cases hy : y ∈ tsupport (ρ a)
    · have hyU := hρ a hy
      have hcut := (A.cutF_pos hyU).ne'
      rcases a with i | x
      · have h1 : discFun v i y = A.cutF (Sum.inl i) y • rd (A.discQ i) (u y) (η y) := by
          rw [← vecE_crd (rd (A.discQ i) (u y) (η y)), ← map_smul]
          simp only [discFun]
          congr 1; funext k
          rw [evH_eq_of_ae _ isOpen_discD discD_sub (continuousOn_discRep hu hc i k) (hr.1 i k)
            (A.discStrip_mem hyU), discRep_apply, A.eq_discPt hyU.1]
          rfl
        simp only [glueTerm]
        rw [h1, map_smul, rdInv_rd (A.discQ_mem i) (A.disc_image i y hyU.1), smul_smul, coef,
          div_mul_cancel₀ _ hcut]
      · have h2 : neckC v x = rd (A.neckQ x) (u x.1) (η x.1) := by
          rw [← vecE_crd (rd (A.neckQ x) (u x.1) (η x.1))]
          simp only [neckC]
          congr 1; funext k
          exact (hr.2 x k).1
        have h1 : neckFun v x y = A.cutF (Sum.inr x) y • (rd (A.neckQ x) (u y) (η y) -
            rd (A.neckQ x) (u x.1) (η x.1)) := by
          rw [← vecE_crd (rd (A.neckQ x) (u y) (η y) - _), ← map_smul]
          simp only [neckFun]
          congr 1; funext k
          by_cases hyx : y = x.1
          · rw [hyx, A.neck_zero, neckVal_zero, sub_self]
            simp
          obtain ⟨p, hp, hp1, -⟩ := A.eq_neckPt hyU.1 hyx
          have hp0 : 0 < p.1 := lt_of_norm_expPolar_lt (T := 0) (by
            rw [hp1]; simpa using mem_ball_zero_iff.1 hyU.2)
          rw [← hp1, neckVal_expPolar, evH_eq_of_ae_half _ (continuousOn_neckRep hu hc x k)
            (neckRep_add_one x k η) (hr.2 x k).2 hp0, neckRep_apply, hp, neckConst_eq,
            Pi.smul_apply, map_sub]
          simp only [cutF, ← hp1, neckCut_expPolar, smul_eq_mul]
        simp only [glueTerm]
        rw [h1, h2, smul_smul, coef, div_mul_cancel₀ _ hcut, ← smul_add, add_sub_cancel, map_smul,
          rdInv_rd (A.neckQ_mem x) (A.neck_image x y hyU.1)]
    · have h1 : ρ a y = 0 := image_eq_zero_of_notMem_tsupport hy
      rcases a with i | x <;> simp only [glueTerm, coef, h1, zero_div, zero_smul, add_zero,
        map_zero]
  rw [glueSec_apply, Finset.sum_congr rfl fun a _ => hterm a, ← Finset.sum_smul]
  have h2 : ∑ a, ρ a y = 1 := by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ y)
  rw [h2, one_smul]

/-- Near a nodal point only its own function of the partition is not zero. -/
lemma eventually_partition (hA : A.IsSeparated) (hρ : ρ.IsSubordinate A.coverU) (x : nodalPts X) :
    ∀ᶠ y in 𝓝 x.1, ρ (Sum.inr x) y = 1 ∧ ∀ a, a ≠ Sum.inr x → ρ a y = 0 := by
  classical
  have h1 : ∀ᶠ y in 𝓝 x.1, ∀ a, a ≠ Sum.inr x → ρ a y = 0 := by
    refine eventually_all.2 fun a => ?_
    by_cases ha : a = Sum.inr x
    · exact Eventually.of_forall fun y h => absurd ha h
    · exact (eventually_zero_of_notMem a fun h => A.notMem_coverU hA ha (hρ a h)).mono
        fun y hy _ => hy
  filter_upwards [h1] with y hy
  refine ⟨?_, hy⟩
  have h2 : ∑ a, ρ a y = 1 := by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ y)
  rwa [Finset.sum_eq_single (Sum.inr x) (fun a _ ha => hy a ha)
    (fun h => absurd (Finset.mem_univ _) h)] at h2

/-- Near a nodal point the glued section is, in the chart, the constant plus the remainder. -/
lemma eventually_glueSec (hA : A.IsSeparated) (hρ : ρ.IsSubordinate A.coverU)
    (v : (A.blocks δ h0 hmono) 0) (x : nodalPts X) :
    ∀ᶠ y in 𝓝 x.1, (glueSec ρ v y : E) =
      rdInv (A.neckQ x) (u y) (neckC v x + neckFun v x y) := by
  have h1 : ∀ᶠ y in 𝓝 x.1, ‖A.neck x y‖ ≤ Real.exp (-2 * Real.pi) := by
    have := (A.neck x).continuousAt (A.neck_mem x)
    filter_upwards [this.preimage_mem_nhds (by
      rw [A.neck_zero]; exact Metric.ball_mem_nhds _ (Real.exp_pos (-2 * Real.pi)))] with y hy
    exact (mem_ball_zero_iff.1 hy).le
  filter_upwards [eventually_partition hA hρ x, h1] with y ⟨hy1, hy2⟩ hy3
  rw [glueSec_apply, Finset.sum_eq_single (Sum.inr x) (fun a _ ha => ?_)
    (fun h => absurd (Finset.mem_univ _) h)]
  · simp only [glueTerm, coef, cutF, hy1, neckCut_eq_one hy3, div_one, one_smul]
  · have h2 := hy2 a ha
    rcases a with i | x' <;> simp only [glueTerm, coef, h2, zero_div, zero_smul, add_zero,
      map_zero]

/-- **The matching condition**: equal constants at a nodal pair give equal values. -/
theorem isMatching_glueSec (hA : A.IsSeparated) (hρ : ρ.IsSubordinate A.coverU)
    (hn : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) {v : (A.blocks δ h0 hmono) 0}
    (hv : ∀ x y : nodalPts X, s(x.1, y.1) ∈ X.nodes → ∀ k, (neckBlock v x k).1 =
      (neckBlock v y k).1) : IsMatchingSection X (glueSec ρ v) := by
  have h1 : ∀ x : nodalPts X, (glueSec ρ v x.1 : E) = rdInv (A.neckQ x) (u x.1) (neckC v x) :=
    fun x => by
      rw [(eventually_glueSec hA hρ v x).self_of_nhds]
      have : neckFun v x x.1 = 0 := by
        simp only [neckFun, A.neck_zero, neckVal_zero]
        exact map_zero vecE
      rw [this, add_zero]
  intro x y hxy
  have hx : x ∈ nodalPts X := ⟨_, hxy, Sym2.mem_mk_left x y⟩
  have hy : y ∈ nodalPts X := ⟨_, hxy, Sym2.mem_mk_right x y⟩
  have h2 : neckC v ⟨x, hx⟩ = neckC v ⟨y, hy⟩ := congrArg vecE (funext (hv ⟨x, hx⟩ ⟨y, hy⟩ hxy))
  rw [h1 ⟨x, hx⟩, h1 ⟨y, hy⟩, A.neckQ_pair ⟨x, hx⟩ ⟨y, hy⟩ hxy, h2]
  simp only [hn x y hxy]

/-! ## 6. The class of the glued section -/

/-- `ρ · (Tψ)⁻¹ h` is of class `(k, δ)` if `h` is so on a neighbourhood of the support of `ρ`. -/
theorem secClass_term {k : ℕ} {d : ℝ} (hd : 0 ≤ d)
    {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {h : X.S → E}
    {T U : Set X.S} (hT : IsClosed T) (hTU : T ⊆ U) (hU : IsOpen U) (hUψ : ∀ y ∈ U, u y ∈ ψ.source)
    (h1 : ∀ y ∈ T, PtClass k d h y) (h2 : ∀ y ∉ T, h y = 0) :
    SecClass k d u (fun y => rdInv ψ (u y) (h y)) := by
  intro y
  by_cases hy : y ∈ T
  · refine ⟨ψ, hψ, hUψ y (hTU hy), (h1 y hy).congr ?_⟩
    filter_upwards [hU.mem_nhds (hTU hy)] with z hz
    rw [rd_rdInv hψ (hUψ z hz)]
  · refine ⟨chartAt E (u y), chartAt_mem _, mem_chart_source E _,
      (PtClass.const hd (0 : E)).congr ?_⟩
    filter_upwards [hT.isOpen_compl.mem_nhds hy] with z hz
    rw [h2 z hz, map_zero, map_zero]

/-- The function of a disc block of level `n` is of class `H^{3+n}_loc`. -/
lemma ptClass_discFun {n : ℕ} (w : (A.blocks δ h0 hmono) n) (i : A.ι) {y : X.S}
    (hy : y ∈ (A.disc i).source) :
    PtClass (3 + n) (δ n) (discFun ((A.blocks δ h0 hmono).toBase n w) i) y := by
  refine ⟨fun _ => ?_, fun h => absurd h (Set.disjoint_left.1 (A.disc_avoid i) hy)⟩
  have h1 : ∀ k, SobInvHloc (3 + n) (fun z => evH (discStrip (A.disc i z))
      (discBlock ((A.blocks δ h0 hmono).toBase n w) i k)) y := fun k => by
    refine (LocClass.iff_hol (A.disc_hol i) hy _).2 ?_
    have h2 := sobInvAt_evH (discBlock ((A.blocks δ h0 hmono).toBase n w) i k) (discLvl w i k)
      (val_discBlock_toBase w i k) (discStrip (A.disc i y))
    refine (h2.comp (L₁ := sobInv_Lℂ) (ψ := discStrip) (φ := stripDisc) rfl
      (Eventually.of_forall fun q => ⟨contDiff_discStrip.contDiffAt, stripDisc_discStrip q,
        (contDiff_stripDisc.contDiffAt).differentiableAt (by simp)⟩)).congr ?_
    filter_upwards [(A.disc i).open_target.mem_nhds ((A.disc i).map_source hy)] with z hz
    simp only [comp_apply, (A.disc i).right_inv hz]
  refine LocClass.congr (LocClass.sum Finset.univ fun k _ => LocClass.clm (h1 k)
    (ContinuousLinearMap.toSpanSingleton ℝ (Module.finBasis ℝ E k)))
    (Eventually.of_forall fun z => ?_)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, discFun, vecE_eq]

/-- The function of a neck block of level `n` is of class `(3 + n, δ_n)`. -/
lemma ptClass_neckFun (hA : A.IsSeparated) {n : ℕ} (w : (A.blocks δ h0 hmono) n) (x : nodalPts X)
    {y : X.S} (hy : y ∈ (A.neck x).source) :
    PtClass (3 + n) (δ n) (neckFun ((A.blocks δ h0 hmono).toBase n w) x) y := by
  have hd := Neck.δ_nonneg δ h0 hmono n
  have h1 : ∀ k, PtClass (3 + n) (δ n) (fun z => neckVal
      (neckBlock ((A.blocks δ h0 hmono).toBase n w) x k).2 (A.neck x z)) y := fun k => by
    set a := (neckBlock ((A.blocks δ h0 hmono).toBase n w) x k).2
    have hab : H.val a = H.val (neckLvl w x k).2 := val_neckBlock_toBase w x k
    refine ⟨fun hyn => ?_, fun hyn => ?_⟩
    · obtain ⟨p, hp, hp1, -⟩ := A.eq_neckPt hy (fun h => hyn (h ▸ x.2))
      have ht : expPolar p ∈ (A.neck x).target := hp1 ▸ (A.neck x).map_source hy
      have h2 : SobInvAt sobInv_Lℂ (3 + n) (neckVal a) (expPolar p) :=
        saG_sobInvAt_expPolar ((sobInvAt_evH a _ hab p).congr
          (Eventually.of_forall fun q => (neckVal_expPolar a q).symm))
      refine (LocClass.iff_hol (A.neck_hol x) hy _).2 ?_
      rw [← hp1]
      refine h2.congr ?_
      filter_upwards [(A.neck x).open_target.mem_nhds ht] with z hz
      simp only [comp_apply, (A.neck x).right_inv hz]
    · have hyx : y = x.1 := congrArg Subtype.val (hA x ⟨y, hyn⟩ hy)
      rw [hyx]
      refine ⟨A.neck x, A.neck_hol x, A.neck_mem x, A.neck_zero x, ?_⟩
      simp only [A.neck_zero, neckVal_zero]
      refine (endClass_evH a _ hab).congr (s₁ := 0) fun p hp => ?_
      rw [(A.neck x).right_inv (A.mem_neck_target hp), neckVal_expPolar]
  refine (PtClass.sum Finset.univ hd fun k _ => (h1 k).clm
    (ContinuousLinearMap.toSpanSingleton ℝ (Module.finBasis ℝ E k))).congr
    (Eventually.of_forall fun z => ?_)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, neckFun, vecE_eq]

/-- **A tuple of level `n` gives a section of class `(3 + n, δ_n)`**, for `δ_n < 2π`. -/
theorem secClass_glueSec (hA : A.IsSeparated) (hρ : ρ.IsSubordinate A.coverU) {n : ℕ}
    (hu : MapClass (E := E) (3 + n) (δ n) u) (hδ : δ n < 2 * Real.pi)
    (w : (A.blocks δ h0 hmono) n) :
    SecClass (3 + n) (δ n) u (glueSec ρ ((A.blocks δ h0 hmono).toBase n w)) := by
  have hk : 3 ≤ 3 + n := Nat.le_add_right 3 n
  have hd := Neck.δ_nonneg δ h0 hmono n
  have hcoef : ∀ a y, PtClass (3 + n) (δ n) (A.coef ρ a) y := fun a y =>
    PtClass.of_smooth hk hd hδ (Eventually.of_forall fun z => (contMDiff_coef hρ a).contMDiffAt)
  have hρc : ∀ a y, PtClass (3 + n) (δ n) (ρ a) y := fun a y =>
    PtClass.of_smooth hk hd hδ (Eventually.of_forall fun z => (ρ a).contMDiff.contMDiffAt)
  refine SecClass.sum hk hu hd _ fun a _ => ?_
  have hz : ∀ y ∉ tsupport (ρ a), ρ a y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  rcases a with i | x
  · have h1 := secClass_term hd (A.discQ_mem i)
      (h := fun y => A.coef ρ (Sum.inl i) y • discFun ((A.blocks δ h0 hmono).toBase n w) i y)
      (isClosed_tsupport (ρ (Sum.inl i))) (hρ (Sum.inl i)) (A.isOpen_coverU _)
      (fun y hy => A.disc_image i y hy.1)
      (fun y hy => (hcoef _ y).smul hk (ptClass_discFun w i (hρ _ hy).1))
      (fun y hy => by rw [coef, hz y hy, zero_div, zero_smul])
    convert h1 using 1
    funext y
    exact (map_smul (rdInv (A.discQ i) (u y)) _ _).symm
  · exact secClass_term hd (A.neckQ_mem x)
      (h := fun y => ρ (Sum.inr x) y • neckC ((A.blocks δ h0 hmono).toBase n w) x +
        A.coef ρ (Sum.inr x) y • neckFun ((A.blocks δ h0 hmono).toBase n w) x y)
      (isClosed_tsupport (ρ (Sum.inr x))) (hρ (Sum.inr x)) (A.isOpen_coverU _)
      (fun y hy => A.neck_image x y hy.1)
      (fun y hy => ((hρc _ y).smul hk (PtClass.const hd _)).add
        ((hcoef _ y).smul hk (ptClass_neckFun hA w x (hρ _ hy).1)))
      (fun y hy => by rw [coef, hz y hy, zero_div, zero_smul, zero_smul, add_zero])

end HolAtlas

end GWMemoir.General
