import SFT.Filler.SectionFilled

/-!
# The values of the Cauchy–Riemann part on a neck

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.7.

Values at every point of the half-cylinders, for a pair with the gluing parameter `a`, `R = φ(|a|)`.

* `gluCut_values`: the functions of `𝑓̂_a(⊕̂_a x)`; `gluCut_zero_values`: they are zero for `s ≥ R/2 + 3`.
* `crPair_values`: the Cauchy–Riemann operators of the two half-cylinders are `½(∂_s w + J ∂_t w)`.
* **`crNeck_values`**: `𝑓̂_a ⊕̂_a` of the Cauchy–Riemann operators of the two halves of the glued map is `β(s - R/2 - 2) ½(∂_s W + J ∂_t W)` on both half-cylinders, `W` the glued map.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Orbit (vecE CRData dbarAt DerivPair SobModel)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

section Cut

variable {ι : Type} [Fintype ι] {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {m : ℕ} {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ}

/-- **The functions of `𝑓̂_a(⊕̂_a x)`** for `0 < s < R`. -/
theorem gluCut_values (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) (hk : 2 ≤ ℓ + m) {x : (pairSc ℓ δ h0 hmono (Option ι)) m} {f g : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : IsRep hk x f)
    (hg : IsRep hk (SFT.gluCut ℓ δ h0 hmono hβ (Option ι) a m x) g) {s : ℝ} (t : ℝ) (hs : 0 < s) (hs' : s < glLength a) :
    g true (s, t) = β (s - glLength a / 2 - 2) • (β (s - glLength a / 2) • f true (s, t) + (1 - β (s - glLength a / 2)) • f false (glLength a - s, glTwist a - t)) ∧
      g false (s, t) = β (s - glLength a / 2 - 2) • (β (glLength a / 2 - s) • f true (glLength a - s, glTwist a - t) + (1 - β (glLength a / 2 - s)) • f false (s, t)) := by
  have hR : 0 < glLength a - s := by linarith
  constructor
  · refine (vecE ι).symm.injective (funext fun o => ?_)
    have h1 := (SFT.PairEnds.isRep_fnC hg (y := (s, t)) hs o).1
    have h2 := (SFT.PairEnds.isRep_fnC hf (y := (s, t)) hs o).1
    have h3 := (SFT.PairEnds.isRep_fnC hf (y := (glLength a - s, glTwist a - t)) hR o).2
    rw [← h1, fnC_gluCut_fst' hβ ha ha' hk x o _ hs'.le]
    simp only [map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← h2, ← h3]
    have e : ((⟨s - glLength a, sub_nonpos.2 hs'.le⟩, (t : S¹) - ((glTwist a : ℝ) : S¹)) : Iic (0 : ℝ) × S¹) = (⟨-(glLength a - s), neg_nonpos.2 hR.le⟩, ((-(glTwist a - t) : ℝ) : S¹)) :=
      Prod.ext (Subtype.ext (neg_sub _ _).symm) ((AddCircle.coe_sub _ _ _).symm.trans (congrArg _ (neg_sub _ _).symm))
    exact congrArg (fun q => β (s - glLength a / 2 - 2) * (β (s - glLength a / 2) * _ + (1 - β (s - glLength a / 2)) * SFT.fnC (Iic 0) (SFT.Orbit.modN ℓ δ h0 hmono) hk (x.2 o) q)) e
  · refine (vecE ι).symm.injective (funext fun o => ?_)
    have h1 := (SFT.PairEnds.isRep_fnC hg (y := (s, t)) hs o).2
    have h2 := (SFT.PairEnds.isRep_fnC hf (y := (s, t)) hs o).2
    have h3 := (SFT.PairEnds.isRep_fnC hf (y := (glLength a - s, glTwist a - t)) hR o).1
    rw [← h1, fnC_gluCut_snd' hβ ha ha' hk x o _ (by simp only; linarith)]
    simp only [map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← h2, ← h3]
    have e1 : - -s - glLength a / 2 - 2 = s - glLength a / 2 - 2 := by ring
    have e2 : -s + glLength a / 2 = glLength a / 2 - s := by ring
    have e3 : -s + glLength a = glLength a - s := by ring
    have e : ((⟨-s + glLength a, by rw [e3]; exact hR.le⟩, ((-t : ℝ) : S¹) + ((glTwist a : ℝ) : S¹)) : Ici (0 : ℝ) × S¹) = (⟨glLength a - s, hR.le⟩, ((glTwist a - t : ℝ) : S¹)) :=
      Prod.ext (Subtype.ext e3) ((AddCircle.coe_add _ _ _).symm.trans (congrArg _ (neg_add_eq_sub _ _)))
    rw [e1, e2]
    exact congrArg (fun q => β (s - glLength a / 2 - 2) * (β (glLength a / 2 - s) * SFT.fnC (Ici 0) (SFT.Orbit.modP ℓ δ h0 hmono) hk (x.1 o) q + (1 - β (glLength a / 2 - s)) * _)) e

/-- They are zero for `s ≥ R/2 + 3`. -/
theorem gluCut_zero_values (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) (hk : 2 ≤ ℓ + m) {x : (pairSc ℓ δ h0 hmono (Option ι)) m} {g : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι}
    (hg : IsRep hk (SFT.gluCut ℓ δ h0 hmono hβ (Option ι) a m x) g) (b : Bool) {y : ℝ × ℝ} (hs : glLength a / 2 + 3 ≤ y.1) : g b y = 0 := by
  have hR := SFT.Orbit.three_lt_glLength ha ha'
  have hy : 0 < y.1 := by linarith
  refine (vecE ι).symm.injective (funext fun o => ?_)
  rw [map_zero]
  cases b
  · rw [← (SFT.PairEnds.isRep_fnC hg hy o).2]
    obtain ⟨u, v, rfl⟩ := SFT.pairMk_surjective m x
    rw [SFT.gluCut_mk hβ ha (ha'.trans_le (SFT.quarter_le_stepRad (by norm_num)))]
    change SFT.fnC (Iic 0) (SFT.Orbit.modN ℓ δ h0 hmono) hk (qNo ℓ δ h0 hmono m _) _ = _
    rw [fnC_modN_mk, repC_mulHL, hβ.zero_of_ge (by simp only; linarith), zero_mul]; rfl
  · rw [← (SFT.PairEnds.isRep_fnC hg hy o).1, fnC_gluCut_fst_zero hβ ha ha' hk x o _ hs]; rfl

end Cut

section Cr

variable {I J : Set ℝ} {E E' : ScBanach} {M : SobModel I E} {N : SobModel I E'} {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype ι]

lemma dbarAt_neg (A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι) (w : ℝ × ℝ → SFT.Orbit.Tgt ι) (c y : ℝ × ℝ) : dbarAt A (fun z => w (c - z)) y = -dbarAt A w (c - y) := by
  simp only [SFT.Orbit.dbarAt, fderiv_refl, _root_.neg_apply, map_neg]
  rw [← neg_add, smul_neg]

lemma continuous_dbarAt {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : Continuous A) {w : ℝ × ℝ → SFT.Orbit.Tgt ι} (hw : ContDiff ℝ 1 w) : Continuous (dbarAt A w) := by
  have h1 := hw.continuous_fderiv one_ne_zero
  exact ((h1.clm_apply continuous_const).add ((hA.comp (continuous_snd.comp hw.continuous)).clm_apply (h1.clm_apply continuous_const))).const_smul (1 / 2 : ℝ)

lemma contDiff_cylMap (D : CRData P ι) (T c : ℝ) (p : P) : ContDiff ℝ 1 (D.cylMap T c p) :=
  ((contDiff_const.mul contDiff_fst).add contDiff_const).prodMk ((D.smooth_q.of_le (by exact_mod_cast le_top)).comp (contDiff_const.prodMk contDiff_snd))

/-- **The values of `𝒟₀(p, k)`** are those of `½(∂_s w + J ∂_t w)`, `w = q + F`, at every point, for a `C¹` function `F` which represents `k`. -/
theorem fnC_crLvl_dbar (D : CRData P ι) (h : DerivPair M N) (hI : HalfSet I J) {m : ℕ} {T : ℝ} {p : P} (hq : D.IsHol T p) (c : ℝ) (k : Option ι → E m) {F : ℝ × ℝ → SFT.Orbit.Tgt ι}
    (hF : ContDiff ℝ 1 F) (hper : ∀ s t, F (s, t + 1) = F (s, t)) (hk : ∀ᵐ y ∂Polyfold.CylinderSobolev.cyl, y.1 ∈ I → M.vfn k y = F y) (s : J) (t : ℝ) :
    vecE ι (fun o => SFT.fnC J N (h.two_le m) (D.crLvl h m (p, k) o) (s, (t : S¹))) = dbarAt (fun z => D.J (p, z)) (D.cylMap T c p + F) (s, t) := by
  set w := D.cylMap T c p + F with hw
  have h1 : ContDiff ℝ 1 w := (contDiff_cylMap D T c p).add hF
  have h2 := continuous_dbarAt (A := fun z => D.J (p, z)) (D.smooth_J.continuous.comp (by fun_prop)) h1
  have h3 : ∀ s t, dbarAt (fun z => D.J (p, z)) w (s, t + 1) = dbarAt (fun z => D.J (p, z)) w (s, t) := fun s t => by
    have e : (fun y => w (y + (0, 1))) = w := funext fun y => by
      simp only [hw, Pi.add_apply, CRData.cylMap, Prod.fst_add, Prod.snd_add, add_zero, D.periodic]
      exact congrArg _ (by have := hper y.1 y.2; rw [show y + ((0 : ℝ), (1 : ℝ)) = (y.1, y.2 + 1) from Prod.ext (add_zero _) rfl]; exact this)
    have := SFT.Orbit.dbarAt_comp_add (fun z => D.J (p, z)) w (0, 1) (s, t)
    rw [e] at this
    rw [this]; congr 1; simp
  have h4 := D.crLvl_eq_dbar_on h hq c (hI.isOpen.prod isOpen_Ioo) subset_rfl k hF.continuous.continuousOn (hk.mono fun y e hy => e hy.1)
  refine (vecE ι).symm.injective (funext fun o => ?_)
  rw [ContinuousLinearEquiv.symm_apply_apply]
  refine SFT.EndSystem.fnC_eq_of_ae_lift N hI (h.two_le m) _ (f := fun s t => (vecE ι).symm (dbarAt (fun z => D.J (p, z)) w ((s : ℝ), t)) o)
    ((continuous_apply o).comp ((vecE ι).symm.continuous.comp (h2.comp (by fun_prop)))) (fun s t => by simp only [h3]) ?_ s t
  filter_upwards [h4, SFT.Orbit.ae_openStrip] with y e1 e2 hy
  have e3 := (e1 ⟨hy, e2.2⟩).2
  have e4 := congrFun (congrArg (vecE ι).symm e3) o
  rw [SobModel.vfn, ContinuousLinearEquiv.symm_apply_apply] at e4
  exact e4

end Cr

section Pair

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype ι] {Dx Dy : CRData P ι} {ℓ : ℕ} {δ : ℕ → ℝ} {hmono : StrictMono δ} {m : ℕ}

/-- The functions of a pair represent its components. -/
theorem IsRep.vfn_eq {h0 : 0 ≤ δ 0} {hk : 2 ≤ ℓ + m} {x : (pairSc ℓ δ h0 hmono (Option ι)) m} {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : IsRep hk x f) :
    (∀ᵐ y ∂Polyfold.CylinderSobolev.cyl, y.1 ∈ Ioi (0 : ℝ) → (SFT.Orbit.modP ℓ δ h0 hmono).vfn x.1 y = f true y) ∧
      ∀ᵐ y ∂Polyfold.CylinderSobolev.cyl, y.1 ∈ Iio (0 : ℝ) → (SFT.Orbit.modN ℓ δ h0 hmono).vfn x.2 y = f false (-y) := by
  constructor
  · have h1 : ∀ᵐ y ∂Polyfold.CylinderSobolev.cyl, ∀ o, (SFT.Orbit.modP ℓ δ h0 hmono).fn (x.1 o) y = SFT.repC hk ((SFT.Orbit.modP ℓ δ h0 hmono).lift (x.1 o)) (y.1, (y.2 : S¹)) := ae_all_iff.2 fun o => SFT.repC_ae hk _
    filter_upwards [h1] with y e hy
    refine (congrArg (vecE ι) (funext fun o => (e o).trans ((SFT.PairEnds.isRep_fnC hf (y := y) hy o).1))).trans ?_
    exact (vecE ι).apply_symm_apply _
  · have h1 : ∀ᵐ y ∂Polyfold.CylinderSobolev.cyl, ∀ o, (SFT.Orbit.modN ℓ δ h0 hmono).fn (x.2 o) y = SFT.repC hk ((SFT.Orbit.modN ℓ δ h0 hmono).lift (x.2 o)) (y.1, (y.2 : S¹)) := ae_all_iff.2 fun o => SFT.repC_ae hk _
    filter_upwards [h1] with y e hy
    have hy' : 0 < (-y).1 := neg_pos.2 hy
    refine (congrArg (vecE ι) (funext fun o => (e o).trans (Eq.trans ?_ (SFT.PairEnds.isRep_fnC hf (y := -y) hy' o).2))).trans ((vecE ι).apply_symm_apply _)
    have e3 : ((⟨- (-y).1, neg_nonpos.2 hy'.le⟩, ((-(-y).2 : ℝ) : S¹)) : Iic (0 : ℝ) × S¹) = (⟨y.1, (show y.1 < 0 from hy).le⟩, ((y.2 : ℝ) : S¹)) := Prod.ext (Subtype.ext (neg_neg _)) (congrArg (fun q : ℝ => (q : S¹)) (neg_neg y.2))
    rw [e3]; rfl

/-- **The values of the Cauchy–Riemann operators of the two half-cylinders.** -/
theorem crPair_values (hℓ : 2 ≤ ℓ) (h0 : 0 < δ 0) {v : P} {T : ℝ} (hx : Dx.IsHol T v) (hy : Dy.IsHol T v) (c c' : ℝ) {k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} {f g : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι}
    {hk : 2 ≤ ℓ + 1 + m} {hk' : 2 ≤ ℓ + m} (hf : IsRep hk k f) (hg : IsRep hk' (crPair Dx Dy hℓ δ h0 hmono m (v, k)) g) {y : ℝ × ℝ} (hy0 : 0 < y.1) :
    g true y = dbarAt (fun z => Dx.J (v, z)) (Dx.cylMap T c v + f true) y ∧ g false y = dbarAt (fun z => Dy.J (v, z)) (Dy.cylMap T c' v + fun z => f false (-z)) (-y) := by
  have hc : ∀ b, ContDiff ℝ 1 (f b) := fun b => (hf.cls b).contDiff_one (by omega)
  obtain ⟨h1, h2⟩ := hf.vfn_eq
  constructor
  · have h3 := fnC_crLvl_dbar Dx (SFT.Orbit.dpP hℓ δ h0.le hmono) SFT.halfPos hx c k.1 (hc true) (hf.cls true).per h1 ⟨y.1, hy0.le⟩ y.2
    refine Eq.trans ?_ h3
    refine Eq.trans ((vecE ι).apply_symm_apply _).symm (congrArg (vecE ι) (funext fun o => ?_))
    exact ((SFT.PairEnds.isRep_fnC hg hy0 o).1).symm
  · have h3 := fnC_crLvl_dbar Dy (SFT.Orbit.dpN hℓ δ h0.le hmono) SFT.halfNeg hy c' k.2 (F := fun z => f false (-z)) ((hc false).comp contDiff_neg)
      (fun s t => by
        have e := (hf.cls false).per (-s) (-(t + 1))
        change f false (-s, -(t + 1)) = f false (-s, -t)
        rw [← e]; congr 2; ring) h2 ⟨-y.1, neg_nonpos.2 hy0.le⟩ (-y.2)
    refine Eq.trans ?_ h3
    refine Eq.trans ((vecE ι).apply_symm_apply _).symm (congrArg (vecE ι) (funext fun o => ?_))
    exact ((SFT.PairEnds.isRep_fnC hg hy0 o).2).symm

/-- The glued function `⊕_a(f)`. -/
def gluFn (β : ℝ → ℝ) (a : ℂ) (f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι) (y : ℝ × ℝ) : SFT.Orbit.Tgt ι :=
  β (y.1 - glLength a / 2) • f true y + (1 - β (y.1 - glLength a / 2)) • f false (glLength a - y.1, glTwist a - y.2)

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ}

/-- **The values on a neck with `a ≠ 0`**: `𝑓̂_a ⊕̂_a` of the Cauchy–Riemann operators of the two halves of the glued map is `β(s - R/2 - 2) ½(∂_s W + J ∂_t W)`, `W = q^x + ⊕_a(f)`, on both half-cylinders. -/
theorem crNeck_values (hℓ : 2 ≤ ℓ) (h0 : 0 < δ 0) (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) {v : P} {T : ℝ} (hx : Dx.IsHol T v) (hm : SFT.Orbit.Matching Dx Dy v (glTwist a)) (c : ℝ)
    {k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} {f g : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} {hk : 2 ≤ ℓ + 1 + m} {hk' : 2 ≤ ℓ + m} (hf : IsRep hk k f)
    (hg : IsRep hk' (SFT.gluCut ℓ δ h0.le hmono hβ (Option ι) a m (crPair Dx Dy hℓ δ h0 hmono m (v, SFT.gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) a m k))) g) {s : ℝ} (t : ℝ) (hs : 0 < s) (hs' : s < glLength a) :
    g true (s, t) = β (s - glLength a / 2 - 2) • dbarAt (fun z => Dx.J (v, z)) (Dx.cylMap T c v + gluFn β a f) (s, t) ∧
      g false (s, t) = β (s - glLength a / 2 - 2) • dbarAt (fun z => Dx.J (v, z)) (Dx.cylMap T c v + gluFn β a f) (glLength a - s, glTwist a - t) := by
  set R := glLength a with hR
  set ϑ := glTwist a with hϑ
  have hR3 : 3 < R / 2 := SFT.Orbit.three_lt_glLength ha ha'
  set W := Dx.cylMap T c v + gluFn β a f with hW
  obtain ⟨f1, hf1⟩ := exists_isRep_one hk (SFT.gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) a m k)
  obtain ⟨g1, hg1⟩ := exists_isRep_one hk' (crPair Dx Dy hℓ δ h0 hmono m (v, SFT.gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) a m k))
  have hyh := hm.isHol hx
  -- the two halves for `s < R/2 + 1`
  have h1 : ∀ s t, 0 < s → s < R / 2 + 1 → g1 true (s, t) = dbarAt (fun z => Dx.J (v, z)) W (s, t) := fun s t h1 h2 => by
    rw [(crPair_values hℓ h0 hx hyh c (c + T * R) hf1 hg1 (y := (s, t)) h1).1]
    refine dbarAt_congr _ ?_
    have : (Ioo 0 (R / 2 + 1)) ×ˢ (univ : Set ℝ) ∈ 𝓝 (s, t) := (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨h1, h2⟩, mem_univ _⟩
    filter_upwards [this] with z hz
    have h3 := (gluCut_values hβ ha ha' hk hf hf1 z.2 hz.1.1 (by linarith [hz.1.2])).1
    rw [hβ.one_of_le _ (by linarith [hz.1.2]), one_smul] at h3
    exact congrArg (Dx.cylMap T c v z + ·) h3
  have h2 : ∀ s t, 0 < s → s < R / 2 + 1 → g1 false (s, t) = dbarAt (fun z => Dx.J (v, z)) W (R - s, ϑ - t) := fun s t h1 h2 => by
    rw [(crPair_values hℓ h0 hx hyh c (c + T * R) hf1 hg1 (y := (s, t)) h1).2]
    have e1 : (fun z => Dy.J (v, z)) = fun z => Dx.J (v, z) := funext fun z => (hm.J_eq z).symm
    rw [e1]
    have e2 : ((R - s, ϑ - t) : ℝ × ℝ) = -(s, t) + (R, ϑ) := Prod.ext (by simp only [Prod.fst_add, Prod.fst_neg]; ring) (by simp only [Prod.snd_add, Prod.snd_neg]; ring)
    rw [e2, ← SFT.Orbit.dbarAt_comp_add]
    refine dbarAt_congr _ ?_
    have : (Ioo (-(R / 2 + 1)) 0) ×ˢ (univ : Set ℝ) ∈ 𝓝 (-(s, t)) := (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨neg_lt_neg h2, neg_lt_zero.2 h1⟩, mem_univ _⟩
    filter_upwards [this] with z hz
    have h3 := (gluCut_values hβ ha ha' hk hf hf1 (s := -z.1) (-z.2) (neg_pos.2 hz.1.2) (by linarith [hz.1.1])).2
    rw [hβ.one_of_le _ (by linarith [hz.1.1]), one_smul] at h3
    have h4 := hm.cylMap_eq T c R 0 z
    rw [Int.cast_zero, sub_zero] at h4
    refine congrArg₂ (· + ·) h4 (h3.trans ?_)
    rw [gluFn]
    have e3 : (z + (R, ϑ)).1 - R / 2 = R / 2 - -z.1 := by simp only [Prod.fst_add]; ring
    have e4 : ((R - (z + (R, ϑ)).1, ϑ - (z + (R, ϑ)).2) : ℝ × ℝ) = (-z.1, -z.2) := Prod.ext (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring)
    have e5 : ((R - -z.1, ϑ - -z.2) : ℝ × ℝ) = z + (R, ϑ) := Prod.ext (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring)
    rw [← hR, ← hϑ, e3, e4, e5]
  obtain ⟨h3, h4⟩ := gluCut_values hβ ha ha' hk' hg1 hg t hs hs'
  have e0 : ((R - (R - s), ϑ - (ϑ - t)) : ℝ × ℝ) = (s, t) := Prod.ext (sub_sub_cancel _ _) (sub_sub_cancel _ _)
  constructor
  · rw [h3]; congr 1
    rcases le_or_gt s (R / 2 - 1) with c1 | c1
    · rw [hβ.one_of_le _ (by linarith), one_smul, sub_self, zero_smul, add_zero, h1 s t hs (by linarith)]
    rcases lt_or_ge s (R / 2 + 1) with c2 | c2
    · rw [h1 s t hs c2, h2 (R - s) (ϑ - t) (by linarith) (by linarith), e0, ← add_smul]; simp
    · rw [hβ.zero_of_ge (by linarith), zero_smul, zero_add, sub_zero, one_smul, h2 (R - s) (ϑ - t) (by linarith) (by linarith), e0]
  · rw [h4]; congr 1
    rcases le_or_gt s (R / 2 - 1) with c1 | c1
    · rw [hβ.zero_of_ge (by linarith), zero_smul, zero_add, sub_zero, one_smul, h2 s t hs (by linarith)]
    rcases lt_or_ge s (R / 2 + 1) with c2 | c2
    · rw [h2 s t hs c2, h1 (R - s) (ϑ - t) (by linarith) (by linarith), ← add_smul]; simp
    · rw [hβ.one_of_le _ (by linarith), one_smul, sub_self, zero_smul, add_zero, h1 (R - s) (ϑ - t) (by linarith) (by linarith)]

end Pair

end SFT.Filler
