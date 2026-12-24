import SFT.Orbit.PolyfoldTools
import SFT.Orbit.CutoffGlue
import SFT.Orbit.ParamComposition

/-!
# Representatives, and smooth families of smooth functions

Tools for the gluing at a periodic orbit (Fish–Hofer, *Polyfold and SFT Notes II*, arXiv 1808.04939,
Sections 3.1 and 3.2).

* `repC_mulHL`, `repC_shH'`: the continuous representatives of `χ(s) u` and of `u(· - R, · - ϑ)`;
  **`repC_plusRep`**: `⊕_a(u, v) = β(s - R/2) u + (1 - β(s - R/2)) v(· - R, · - ϑ)` as a function.
* **`exists_smoothFamily`**: let `f(p, s, t)` be smooth, `1`-periodic in `t`, for `p` in an open set `O` of a
  finite-dimensional space, and zero for `|s| ≥ S`.  Then `p ↦ f(p, ·, ·)` is an sc-smooth map from `O` to the
  scale `H^{ℓ+m,δ_m}(I × S¹)`.  This is used for the terms `β(s - R/2 - 2) q^x` of the source, where the
  standard map `q^x` and `R` depend on finitely many parameters.
  The proof writes `f(p, s, t) = Ψ(p, t, h(s))` with `h = (χ₁(s), χ₂(s) s)`, `Ψ(p, t, z) = z₁ f(p, z₂, t)`, and applies
  the theorem on composition with parameters.
* **`exists_orbitFamily`**: the same for the pairs of maps with values in `ℝ × ℝᴺ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open SFT.Orbit (SobModel composition_restr_open)

/-! ## 1. Continuous representatives -/

section Rep

variable {d : ℝ} {hd : 0 ≤ d} {k : ℕ}

lemma halfSet_univ : HalfSet univ univ := ⟨isOpen_univ, subset_rfl, subset_closure, fun S =>
  ⟨|S|, mem_univ _, by rw [abs_abs]; exact le_abs_self S⟩⟩

/-- Two continuous functions on `ℝ × S¹` which agree almost everywhere are equal. -/
lemma eq_of_ae_circle {F G : ℝ × S1 → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ᵐ y ∂cyl, F (y.1, (y.2 : S1)) = G (y.1, (y.2 : S1))) : F = G := by
  have h1 := halfSet_univ.eq_of_ae (F := fun p : ↥(univ : Set ℝ) × S1 => F (p.1, p.2))
    (G := fun p : ↥(univ : Set ℝ) × S1 => G (p.1, p.2)) (hF.comp (by fun_prop))
    (hG.comp (by fun_prop)) (h.mono fun y hy _ => hy)
  exact funext fun p => congrFun h1 (⟨p.1, mem_univ _⟩, p.2)

/-- The continuous representative is the only continuous function in the class. -/
lemma repC_eq (hk : 2 ≤ k) (u : H k hd) {F : ℝ × S1 → ℝ} (hF : Continuous F)
    (h : ∀ᵐ y ∂cyl, H.val u y = F (y.1, (y.2 : S1))) : repC hk u = F := by
  refine eq_of_ae_circle (continuous_repC hk u) hF ?_
  filter_upwards [h, repC_ae hk u] with y h1 h2
  rw [← h2, h1]

/-- The representative of `χ(s) u`. -/
lemma repC_mulHL (hk : 2 ≤ k) {χ : ℝ → ℝ} (hχ : Mult k χ) (u : H k hd) (x : ℝ × S1) :
    repC hk (mulHL χ hχ u) x = χ x.1 * repC hk u x := by
  have hc : Continuous fun x : ℝ × S1 => χ x.1 * repC hk u x :=
    (hχ.smooth.continuous.comp continuous_fst).mul (continuous_repC hk u)
  refine congrFun (repC_eq hk _ hc ?_) x
  filter_upwards [val_mulHL χ hχ u, repC_ae hk u] with y h1 h2
  exact h1.trans (congrArg (χ y.1 * ·) h2)

/-- `t ↦ t - ϑ` in the coordinate `(0,1]` is the rotation of `S¹`. -/
lemma coe_shT_snd (R ϑ : ℝ) (y : ℝ × ℝ) : ((shT R ϑ y).2 : S1) = (y.2 : S1) - (ϑ : S1) := by
  obtain ⟨n, hn⟩ := rot_int ϑ y.2
  change ((rot ϑ y.2 : ℝ) : S1) = _
  rw [hn, coeCircle_add_intCast, AddCircle.coe_sub]

/-- **The representative of `u(· - R, · - ϑ)`.** -/
lemma repC_shH' (hk : 2 ≤ k) (R ϑ : ℝ) (u : H k hd) (x : ℝ × S1) :
    repC hk (shH R ϑ u) x = repC hk u (x.1 - R, x.2 - (ϑ : S1)) := by
  have hc : Continuous fun x : ℝ × S1 => repC hk u (x.1 - R, x.2 - (ϑ : S1)) :=
    (continuous_repC hk u).comp (by fun_prop)
  refine congrFun (repC_eq hk _ hc ?_) x
  filter_upwards [val_shH R ϑ u, (measurePreserving_shT R ϑ).quasiMeasurePreserving.ae
    (repC_ae hk u)] with y h1 h2
  refine h1.trans (h2.trans ?_)
  rw [coe_shT_snd]
  rfl

/-- The representative of a test function. -/
lemma repC_toH (hk : 2 ≤ k) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (s t : ℝ) :
    repC hk (toH k hd hφ) (s, (t : S1)) = φ (s, t) := by
  have hc : Continuous fun x : ℝ × S1 => Periodic.lift (f := fun t => φ (x.1, t)) (c := 1)
      (fun t => hφ.periodic x.1 t) x.2 := by
    have h : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) ((↑) : ℝ → S1)) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    rw [← h.continuous_comp_iff]
    exact hφ.smooth.continuous
  exact congrFun (repC_eq hk _ hc (SobAlg.val_toH_ae hd hφ)) (s, (t : S1))

/-- **The glued function**: `⊕_a(u, v)(s,t) = β(s - R/2) u(s,t) + (1 - β(s - R/2)) v(s - R, t - ϑ)`. -/
theorem repC_plusRep (hk : 2 ≤ k) {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (u v : H k hd)
    (x : ℝ × S1) : repC hk (plusRep hβ R ϑ u v) x =
      β (x.1 - R / 2) * repC hk u x +
        (1 - β (x.1 - R / 2)) * repC hk v (x.1 - R, x.2 - (ϑ : S1)) := by
  rw [plusRep, repC_add, Pi.add_apply, repC_mulHL, repC_mulHL, repC_shH']
  rfl

end Rep

/-! ## 2. Smooth families -/

section Bump

/-- A smooth function of `s` which is `1` for `|s| ≤ S` and `0` for `|s| ≥ S + 1`, `S ≥ 0`. -/
def sBump (S s : ℝ) : ℝ := Real.smoothTransition (((S + 1) ^ 2 - s ^ 2) / (2 * S + 1))

variable {S : ℝ}

lemma contDiff_sBump (S : ℝ) : ContDiff ℝ ∞ (sBump S) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

lemma sBump_one (hS : 0 ≤ S) {s : ℝ} (h : |s| ≤ S) : sBump S s = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div (by linarith)]
  have := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  nlinarith

lemma sBump_zero (hS : 0 ≤ S) {s : ℝ} (h : S + 1 ≤ |s|) : sBump S s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith))
  have h1 : (S + 1) ^ 2 ≤ |s| ^ 2 := pow_le_pow_left₀ (by linarith) h 2
  rw [sq_abs] at h1
  linarith

lemma isTest_sBump (hS : 0 ≤ S) : IsTest (fun x : ℝ × ℝ => sBump S x.1) :=
  isTest_of_s (contDiff_sBump S) fun _ h => sBump_zero hS h

lemma isTest_sBump_mul (hS : 0 ≤ S) : IsTest (fun x : ℝ × ℝ => sBump S x.1 * x.1) :=
  isTest_of_s (χ := fun s => sBump S s * s) (R := S + 1) ((contDiff_sBump S).mul contDiff_id) fun s h => by
    simp only [sBump_zero hS h, zero_mul]

end Bump

section Family

variable {I J : Set ℝ} (hI : HalfSet I J) (hIm : MeasurableSet I) (ℓ : ℕ) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The class of a test function is a smooth point. -/
lemma toH_mem_smooth {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    ((SobModel.restr ℓ δ h0 hmono I hIm).π 0 (toH _ _ hφ)) ∈
      (scRestrOff ℓ δ h0 hmono I hIm).smooth := by
  set M := SobModel.restr ℓ δ h0 hmono I hIm
  refine ((scRestrOff ℓ δ h0 hmono I hIm).mem_smooth_iff).2 fun m => ⟨M.π m (toH _ _ hφ), ?_⟩
  refine (M.eq_iff m 0 _ (toH _ _ hφ)).2 ?_
  filter_upwards [SobAlg.val_toH_ae (k := M.k m) (M.δ_nonneg m) hφ,
    SobAlg.val_toH_ae (k := M.k 0) (M.δ_nonneg 0) hφ] with y h1 h2 _
  rw [h1, h2]

variable {ℓ δ h0 hmono} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {κ : Type} [Fintype κ]

include hI in
/-- **Smooth families of smooth functions with bounded support** depend sc-smoothly on the
parameter, as elements of `H^{ℓ,δ}(I × S¹)`. -/
theorem exists_smoothFamily (hℓ : 2 ≤ ℓ) {O : Set P} (hO : IsOpen O) {f : κ → P × ℝ × ℝ → ℝ}
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (O ×ˢ univ))
    (hper : ∀ j, ∀ p ∈ O, ∀ s t, f j (p, s, t + 1) = f j (p, s, t)) {S : ℝ}
    (hS : ∀ j, ∀ p ∈ O, ∀ s ∈ I, S ≤ |s| → ∀ t, f j (p, s, t) = 0) :
    ∃ F : P → (vecSc κ (scRestrOff ℓ δ h0 hmono I hIm)) 0,
      IsScSmooth (E := ScBanach.const P) (F := vecSc κ (scRestrOff ℓ δ h0 hmono I hIm)) O F ∧
      ∀ p ∈ O, ∀ j (s : J) (t : ℝ),
        fnC J (SobModel.restr ℓ δ h0 hmono I hIm) (m := 0) hℓ (F p j) (s, (t : S1)) = f j (p, s, t) := by
  set M := SobModel.restr ℓ δ h0 hmono I hIm with hM
  set S' := max S 0
  have hS' : 0 ≤ S' := le_max_right _ _
  set Ψ : κ → P × ℝ × (Bool → ℝ) → ℝ := fun j q => q.2.2 true * f j (q.1, q.2.2 false, q.2.1)
  have hΨ : ∀ j, ContDiffOn ℝ ∞ (Ψ j) (O ×ˢ univ) := fun j => by
    have h1 : ContDiff ℝ ∞ fun q : P × ℝ × (Bool → ℝ) => q.2.2 true :=
      (contDiff_apply ℝ ℝ true).comp (contDiff_snd.comp contDiff_snd)
    have h2 : ContDiff ℝ ∞ fun q : P × ℝ × (Bool → ℝ) => q.2.2 false :=
      (contDiff_apply ℝ ℝ false).comp (contDiff_snd.comp contDiff_snd)
    have h3 : ContDiff ℝ ∞ fun q : P × ℝ × (Bool → ℝ) => (q.1, q.2.2 false, q.2.1) :=
      contDiff_fst.prodMk (h2.prodMk (contDiff_fst.comp contDiff_snd))
    exact h1.contDiffOn.mul ((hf j).comp h3.contDiffOn fun q hq => ⟨hq.1, mem_univ _⟩)
  obtain ⟨N, hN, -, hv⟩ := composition_restr_open (ℓ := ℓ) (δ := δ) (h0 := h0) (hmono := hmono)
    (I := I) (hI := hIm) hℓ hO hΨ
    (fun j p hp t z => congrArg (z true * ·) (hper j p hp _ _)) (fun j p _ t => zero_mul _)
  have hS1 : 0 ≤ S' + 1 := by linarith
  set h : (finPiSc fun _ : Bool => scRestrOff ℓ δ h0 hmono I hIm) 0 := fun b =>
    Bool.rec (M.π 0 (toH _ _ (isTest_sBump_mul hS1))) (M.π 0 (toH _ _ (isTest_sBump hS'))) b
  have hh : h ∈ (finPiSc fun _ : Bool => scRestrOff ℓ δ h0 hmono I hIm).smooth := by
    refine ((finPiSc fun _ : Bool => scRestrOff ℓ δ h0 hmono I hIm).mem_smooth_iff).2 fun m => ?_
    obtain ⟨y, hy⟩ := ((scRestrOff ℓ δ h0 hmono I hIm).mem_smooth_iff).1
      (toH_mem_smooth hIm ℓ δ h0 hmono (isTest_sBump_mul hS1)) m
    obtain ⟨y', hy'⟩ := ((scRestrOff ℓ δ h0 hmono I hIm).mem_smooth_iff).1
      (toH_mem_smooth hIm ℓ δ h0 hmono (isTest_sBump hS')) m
    refine ⟨fun b => Bool.rec y y' b, funext fun b => ?_⟩
    refine (congrFun (finPiScale_toBase (fun _ => (scRestrOff ℓ δ h0 hmono I hIm).toScScale) m _) b).trans ?_
    cases b
    · exact hy
    · exact hy'
  have hOd : IsScDomain (ScBanach.const P) O := (⟨isPartialQuadrant_univ _, O, hO,
    (inter_univ _).symm⟩ : IsRelOpenInQuadrant (ScBanach.const P) univ O).isScDomain
  have hOd' := isScDomain_famDom (X := finPiSc fun _ : Bool => scRestrOff ℓ δ h0 hmono I hIm) hO
  have hN' : IsScSmooth (famDom (finPiSc fun _ : Bool => scRestrOff ℓ δ h0 hmono I hIm) O) N := by
    have e : famDom (finPiSc fun _ : Bool => scRestrOff ℓ δ h0 hmono I hIm) O = O ×ˢ univ :=
      Set.ext fun q => ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
    rw [e]; exact hN
  have hid : IsScSmooth (E := ScBanach.const P) (F := ScBanach.const P) O fun p => p :=
    (ScOperator.id (ScBanach.const P)).isScSmooth hOd
  have hc : IsScSmooth (E := ScBanach.const P)
      (F := finPiSc fun _ : Bool => scRestrOff ℓ δ h0 hmono I hIm) O fun _ => h :=
    isScSmooth_const_of_mem_smooth hOd hh
  refine ⟨fun p => N (p, h), IsScSmooth.comp hOd hOd' hN' (hid.scPair hOd hc)
    fun p hp => hp, fun p hp j => ?_⟩
  have hf0 : ContDiff ℝ ∞ fun x : ℝ × ℝ => f j (p, x.1, x.2) :=
    contDiffOn_univ.1 ((hf j).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun x _ => ⟨hp, mem_univ _⟩)
  have hFc : Continuous fun x : J × S1 => Periodic.lift (f := fun t => f j (p, x.1, t)) (c := 1)
      (fun t => hper j p hp x.1 t) x.2 := by
    have h : IsOpenQuotientMap (Prod.map (id : J → J) ((↑) : ℝ → S1)) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    rw [← h.continuous_comp_iff]
    exact hf0.continuous.comp (by fun_prop : Continuous fun x : J × ℝ => ((x.1 : ℝ), x.2))
  have key := hI.eq_of_ae (continuous_restrC (J := J) (M.δ_nonneg 0) hℓ (M.lift (N (p, h) j))) hFc (by
    filter_upwards [hv p hp h j, M.fn_π (toH _ _ (isTest_sBump_mul hS1)),
      M.fn_π (toH _ _ (isTest_sBump hS')), SobAlg.val_toH_ae (k := M.k 0) (M.δ_nonneg 0)
        (isTest_sBump_mul hS1), SobAlg.val_toH_ae (k := M.k 0) (M.δ_nonneg 0) (isTest_sBump hS'),
      repC_ae hℓ (M.lift (N (p, h) j))] with y h1 h2 h3 h4 h5 h6 hy
    change repC hℓ (M.lift (N (p, h) j)) (y.1, (y.2 : S1)) = f j (p, y.1, y.2)
    refine h6.symm.trans ((h1 hy).trans ?_)
    have e1 : M.fn (m := 0) (h false) y = sBump (S' + 1) y.1 * y.1 := (h2 hy).trans h4
    have e2 : M.fn (m := 0) (h true) y = sBump S' y.1 := (h3 hy).trans h5
    change M.fn (m := 0) (h true) y * f j (p, M.fn (m := 0) (h false) y, y.2) = f j (p, y.1, y.2)
    rw [e1, e2]
    rcases le_total |y.1| (S' + 1) with h7 | h7
    · rw [sBump_one hS1 h7, one_mul]
      rcases le_total |y.1| S' with h8 | h8
      · rw [sBump_one hS' h8, one_mul]
      · rw [hS j p hp y.1 hy ((le_max_left _ _).trans h8), mul_zero]
    · rw [sBump_zero hS' h7, zero_mul, hS j p hp y.1 hy
        ((le_max_left _ _).trans ((le_add_of_nonneg_right zero_le_one).trans h7))])
  intro s t
  exact congrFun key (s, (t : S1))

end Family

/-! ## 3. Pairs of maps with values in `ℝ × ℝᴺ` -/

section Orbit

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma contDiff_crd_fam (i : Option (Fin N)) : ContDiff ℝ ∞ (crd (N := N) i) := by
  cases i with
  | none => exact contDiff_fst
  | some i => exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd

variable (N δ h0 hmono) in
/-- `((h^x_i)_i, (h^y_i)_i) ↦ ((h^x_i, h^y_i))_i`. -/
def swapSc : ScOperator (pairSc 3 δ h0 hmono (Option (Fin N))) (orbitSc N δ h0 hmono) :=
  piOp fun i => pairOp ((projOp _ i).comp (fstSc _ _)) ((projOp _ i).comp (sndSc _ _))

lemma swapSc_apply (m : ℕ) (x : (pairSc 3 δ h0 hmono (Option (Fin N))) m) (i : Option (Fin N)) :
    swapSc N δ h0 hmono m x i = (x.1 i, x.2 i) := rfl

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Smooth families of pairs of maps on the half-cylinders with values in `ℝ × ℝᴺ`**, with bounded
support, depend sc-smoothly on the parameter as elements of `H^{3,δ}(D, ℝ × ℝᴺ)`. -/
theorem exists_orbitFamily {O : Set P} (hO : IsOpen O) {f g : P × ℝ × ℝ → Tgt N}
    (hf : ContDiffOn ℝ ∞ f (O ×ˢ univ)) (hg : ContDiffOn ℝ ∞ g (O ×ˢ univ))
    (hfp : ∀ p ∈ O, ∀ s t, f (p, s, t + 1) = f (p, s, t))
    (hgp : ∀ p ∈ O, ∀ s t, g (p, s, t + 1) = g (p, s, t)) {S : ℝ}
    (hfS : ∀ p ∈ O, ∀ s, S ≤ s → ∀ t, f (p, s, t) = 0)
    (hgS : ∀ p ∈ O, ∀ s, s ≤ -S → ∀ t, g (p, s, t) = 0) :
    ∃ F : P → (orbitSc N δ h0 hmono) 0,
      IsScSmooth (E := ScBanach.const P) (F := orbitSc N δ h0 hmono) O F ∧
      ∀ p ∈ O, (∀ (s : Ici (0 : ℝ)) (t : ℝ), valP (F p) (s, (t : S1)) = f (p, s, t)) ∧
        ∀ (s : Iic (0 : ℝ)) (t : ℝ), valN (F p) (s, (t : S1)) = g (p, s, t) := by
  obtain ⟨F, hF, hF'⟩ := exists_smoothFamily (δ := δ) (h0 := h0) (hmono := hmono) (ℓ := 3)
    (κ := Option (Fin N)) (S := S) halfPos measurableSet_Ioi (by norm_num) hO
    (f := fun i x => crd i (f x)) (fun i => (contDiff_crd_fam i).comp_contDiffOn hf)
    (fun i p hp s t => congrArg (crd i) (hfp p hp s t)) (fun i p hp s hs h t => by
      rw [abs_of_pos hs] at h; simp only [hfS p hp s h t, crd_zero])
  obtain ⟨G, hG, hG'⟩ := exists_smoothFamily (δ := δ) (h0 := h0) (hmono := hmono) (ℓ := 3)
    (κ := Option (Fin N)) (S := S) halfNeg measurableSet_Iio (by norm_num) hO
    (f := fun i x => crd i (g x)) (fun i => (contDiff_crd_fam i).comp_contDiffOn hg)
    (fun i p hp s t => congrArg (crd i) (hgp p hp s t)) (fun i p hp s hs h t => by
      rw [abs_of_neg hs] at h
      simp only [hgS p hp s (by linarith) t, crd_zero])
  have hOd : IsScDomain (ScBanach.const P) O := (⟨isPartialQuadrant_univ _, O, hO,
    (inter_univ _).symm⟩ : IsRelOpenInQuadrant (ScBanach.const P) univ O).isScDomain
  refine ⟨fun p => swapSc N δ h0 hmono 0 (F p, G p),
    IsScSmooth.comp hOd (isScDomain_univ _) ((swapSc N δ h0 hmono).isScSmooth (isScDomain_univ _))
      (hF.scPair hOd hG) (fun _ _ => mem_univ _), fun p hp => ⟨fun s t => ?_, fun s t => ?_⟩⟩
  · exact crd_ext fun i => (crd_ofCrd _ i).trans (hF' p hp i s t)
  · exact crd_ext fun i => (crd_ofCrd _ i).trans (hG' p hp i s t)

end Orbit

end SFT
