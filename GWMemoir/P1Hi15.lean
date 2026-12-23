import GWMemoir.P1Hi14

/-!
# Countably many charts for the stable maps on the chain of three spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22, for the types
`chain m` of the stable maps of the class `[ℙ¹]`: two nodes.

* `P1hiSmC Q`: the condition `Q` holds for all small radii of the sections, and then for all small
  bounds of the gluing parameters;
* `p1hiGoodC w₀ w₁`, `p1hi_norm_chain`: the normalized maps, with the slice points `e₀`, `e₁` on the
  main sphere and values in a dense set;
* **`p1hi_countable_chain`**: countably many charts with the conditions `P1hhOK` and `Q` and with
  the labellings `p1cdTau m` contain every stable map of the types `chain m` over the gluing
  parameters `(0, 0)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory TopologicalSpace
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The normalization -/

/-- **The normalized maps on the chain** with the values `w₀`, `w₁` at the slice points. -/
def p1hiGoodC (d : ℝ) (w₀ w₁ : S2) : Set C(chain3.X.S, S2) :=
  {u | P1jcReg chain3.X 3 d u ∧ (∀ x y, s(x, y) ∈ chain3.X.nodes → u x = u y) ∧
    chain3.X.area omS2 u (NTSph.comp chain3.k 0 (pt 0)) = p1soA ∧
    chain3.X.area omS2 u (NTSph.comp chain3.k 1 (pt 0)) = 0 ∧
    chain3.X.area omS2 u (NTSph.comp chain3.k 2 (pt 0)) = 0 ∧
    P1hiLow (fun z => u (NTSph.comp chain3.k 0 z)) (pt 0) ∧
    P1hiLow (fun z => u (NTSph.comp chain3.k 0 z)) (pt 1) ∧
    (Injective fun i : Fin 3 => u (NTSph.comp chain3.k 0 (pt i))) ∧
    u (NTSph.comp chain3.k 0 (pt 0)) = w₀ ∧ u (NTSph.comp chain3.k 0 (pt 1)) = w₁}

/-- Regular points of a map on the chain on the main sphere. -/
lemma p1hi_reg_cmp0 {u : chain3.X.S → S2} {d : ℝ} (hreg : P1jcReg chain3.X 3 d u) (hd : 0 < d)
    (hd' : d ≤ 2 * Real.pi)
    (hA0 : chain3.X.area omS2 u (NTSph.comp chain3.k 0 (pt 0)) = p1soA) (Z : Set S2)
    (hZ : Z.Finite) : ∃ q : S2, u (NTSph.comp chain3.k 0 q) ∉ Z ∧
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun z : S2 => u (NTSph.comp chain3.k 0 z)) q ∧
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => u (NTSph.comp chain3.k 0 z)) q) := by
  obtain ⟨y, hy, hyZ, hC, hi⟩ := p1hi_exists_reg_pt hreg hd hd' hA0 hZ
  rw [ntoc_connectedComponent_eq (T := chain3) 0 (pt 0)] at hy
  obtain ⟨q, rfl⟩ := hy
  refine ⟨q, hyZ, (NTSph.contMDiffAt_comp_iff chain3.k 0 u q).1 hC, ?_⟩
  have h5 := NTSph.mfderiv_comp_eq (I' := 𝓘(ℝ, E2)) (N := S2) chain3.k 0 u q
  intro a b hab
  have k1 := congrArg (fun L : E2 →L[ℝ] E2 => L a) h5
  have k2 := congrArg (fun L : E2 →L[ℝ] E2 => L b) h5
  exact hi ((k1.trans hab).trans k2.symm)

/-- **The normalization of a stable map on the chain**: up to an automorphism of the nodal domain
the slice points are `e₀`, `e₁`, with values in a given dense set. -/
theorem p1hi_norm_chain {d : ℝ} (hd : 0 < d) (hd' : d ≤ 2 * Real.pi) {W : Set S2} (hW : Dense W)
    (lab : Equiv.Perm (Fin 3)) {u : chain3.X.S → S2} (hreg : P1jcReg (chain3Dom lab) 3 d u)
    (hm : ∀ x y, s(x, y) ∈ chain3.X.nodes → u x = u y)
    (hA0 : (chain3Dom lab).area omS2 u (NTSph.comp chain3.k 0 (pt 0)) = p1soA)
    (hA1 : (chain3Dom lab).area omS2 u (NTSph.comp chain3.k 1 (pt 0)) = 0)
    (hA2 : (chain3Dom lab).area omS2 u (NTSph.comp chain3.k 2 (pt 0)) = 0) :
    ∃ w₀ ∈ W, ∃ w₁ ∈ W, ∃ u' ∈ p1hiGoodC d w₀ w₁, ∃ f : (chain3Dom lab).Iso (chain3Dom lab),
      ∀ z : chain3.X.S, u' z = u (f.φ z) := by
  have hreg2 : P1jcReg chain3.X 3 d u := ⟨hreg.1, hreg.2, hreg.3⟩
  obtain ⟨q₀, q₁, ⟨w0, w1⟩, ⟨h02, h12, h01⟩, hq⟩ :=
    p1hi_two_slices (p1hi_reg_cmp0 hreg2 hd hd' hA0) hW
  have k01 : q₀ ≠ q₁ := fun e => h01 (congrArg (fun q : S2 => u (NTSph.comp chain3.k 0 q)) e)
  have k02 : q₀ ≠ pt 2 := fun e => h02 (congrArg (fun q : S2 => u (NTSph.comp chain3.k 0 q)) e)
  have k12 : q₁ ≠ pt 2 := fun e => h12 (congrArg (fun q : S2 => u (NTSph.comp chain3.k 0 q)) e)
  obtain ⟨m0, m1, m2⟩ := p1hgConf_mob k01 k02 k12
  set κ := p1hgConf q₀ q₁ k01 k02 k12
  set f := p1clsChainIso lab (p1MobAut κ) m2 with hf
  set u' : chain3.X.S → S2 := fun z => u (f.φ z) with hu'
  have hf0 : ∀ z : S2, f.φ (NTSph.comp chain3.k 0 z) = NTSph.comp chain3.k 0 (p1Mob κ z) :=
    fun z => (p1clsChainD_comp (p1MobAut κ) 0 z).trans (by rw [if_pos rfl]; rfl)
  have hfv : ∀ (v : Fin (chain3.k + 1)) (z : S2), v ≠ 0 →
      f.φ (NTSph.comp chain3.k v z) = NTSph.comp chain3.k v z := fun v z hv =>
    (p1clsChainD_comp (p1MobAut κ) v z).trans (by rw [if_neg hv])
  have hu0 : ∀ z : S2, u' (NTSph.comp chain3.k 0 z) = u (NTSph.comp chain3.k 0 (p1Mob κ z)) :=
    fun z => congrArg u (hf0 z)
  have hr1 := p1hc_reg_comp f hreg
  have hr' : P1jcReg chain3.X 3 d u' := ⟨hr1.1, hr1.2, hr1.3⟩
  have ha := p1hc_area_comp f le_rfl hd hd' hreg
  have a0 : chain3.X.area omS2 u' (NTSph.comp chain3.k 0 (pt 0)) = p1soA := by
    refine (ha (NTSph.comp chain3.k 0 (pt 0))).trans (Eq.trans ?_ hA0)
    rw [hf0]
    exact p1so_area_congr_comp (X := chain3Dom lab) (p1hh_comp_congr 0 _ _)
  have a1 : chain3.X.area omS2 u' (NTSph.comp chain3.k 1 (pt 0)) = 0 :=
    (ha (NTSph.comp chain3.k 1 (pt 0))).trans (by rw [hfv 1 _ (by decide)]; exact hA1)
  have a2 : chain3.X.area omS2 u' (NTSph.comp chain3.k 2 (pt 0)) = 0 :=
    (ha (NTSph.comp chain3.k 2 (pt 0))).trans (by rw [hfv 2 _ (by decide)]; exact hA2)
  have hm' : ∀ x y, s(x, y) ∈ chain3.X.nodes → u' x = u' y := fun x y hxy =>
    hm _ _ (by
      have h1 : Sym2.map f.φ s(x, y) ∈ (chain3Dom lab).nodes := by
        rw [← f.nodes]; exact mem_image_of_mem _ hxy
      exact h1)
  have low : ∀ p, p ≠ pt 2 → (p1Mob κ p = q₀ ∨ p1Mob κ p = q₁) →
      P1hiLow (fun z => u' (NTSph.comp chain3.k 0 z)) p := fun p hp hpq => by
    have h2 := p1hi_low_comp (f := fun z => u (NTSph.comp chain3.k 0 z)) (p1MobAut κ) hp
      (hq _ hpq).1 (hq _ hpq).2
    rw [funext hu0]; exact h2
  have v0 : u' (NTSph.comp chain3.k 0 (pt 0)) = u (NTSph.comp chain3.k 0 q₀) :=
    (hu0 _).trans (congrArg (fun q : S2 => u (NTSph.comp chain3.k 0 q)) m0)
  have v1 : u' (NTSph.comp chain3.k 0 (pt 1)) = u (NTSph.comp chain3.k 0 q₁) :=
    (hu0 _).trans (congrArg (fun q : S2 => u (NTSph.comp chain3.k 0 q)) m1)
  have v2 : u' (NTSph.comp chain3.k 0 (pt 2)) = u (NTSph.comp chain3.k 0 (pt 2)) :=
    (hu0 _).trans (congrArg (fun q : S2 => u (NTSph.comp chain3.k 0 q)) m2)
  have hval : Injective fun i : Fin 3 => u' (NTSph.comp chain3.k 0 (pt i)) := by
    refine (congrArg Injective (funext fun i => ?_)).mpr (p1so_inj3 h01 h02 h12)
    fin_cases i
    exacts [v0, v1, v2]
  exact ⟨_, w0, _, w1, ⟨u', hr'.continuous⟩, ⟨hr', hm', a0, a1, a2, low _ pt0_ne_pt2 (Or.inl m0),
    low _ p1np_pt1_ne_pt2 (Or.inr m1), hval, v0, v1⟩, f, fun z => rfl⟩

/-! ## 2. Countably many charts -/

section Main

variable (C : NTChart chain3 ntCentre3)

/-- **A condition on the charts which holds for all small radii**: there is `r₁ > 0` such that for
every chart `D` with `P1hhOK` and `r ≤ r₁` the condition holds after lowering the bound `s` of the
gluing parameters below some `s₀(D) > 0`. -/
def P1hiSmC (Q : P1hhDat → Prop) : Prop :=
  ∃ r₁ > 0, ∀ D : P1hhDat, P1hhOK C D → D.r ≤ r₁ →
    ∃ s₀ > 0, ∀ (s : ℝ) (hs : 0 < s), s ≤ s₀ → s ≤ D.s → Q { D with s := s, spos := hs }

lemma P1hiSmC.and {Q Q' : P1hhDat → Prop} (h : P1hiSmC C Q) (h' : P1hiSmC C Q') :
    P1hiSmC C fun D => Q D ∧ Q' D := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨r', hr', h'⟩ := h'
  refine ⟨min r r', lt_min hr hr', fun D hO hD => ?_⟩
  obtain ⟨s, hs, k⟩ := h D hO (hD.trans (min_le_left _ _))
  obtain ⟨s', hs', k'⟩ := h' D hO (hD.trans (min_le_right _ _))
  exact ⟨min s s', lt_min hs hs', fun t ht h1 h2 => ⟨k t ht (h1.trans (min_le_left _ _)) h2,
    k' t ht (h1.trans (min_le_right _ _)) h2⟩⟩

/-- A condition on the radius `r` alone. -/
lemma p1hiSmC_of_rad {Q : ℝ → Prop} {r₁ : ℝ} (hr : 0 < r₁) (h : ∀ r, 0 < r → r ≤ r₁ → Q r) :
    P1hiSmC C fun D => Q D.r :=
  ⟨r₁, hr, fun D _ hD => ⟨1, one_pos, fun _ _ _ _ => h _ D.pos hD⟩⟩

/-- The maps in the chart `D` over the gluing parameters `(0, 0)`. -/
def p1hiCovC (D : P1hhDat) : Set (chain3.X.S → S2) :=
  {u | ∃ y : (ntEuSc C) 0, ‖y‖ < D.r ∧ D.A.act (p1hhU C y) = u}

variable (hL : C.L = p1NLoc) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)

include hL hσ in
/-- **Countably many charts for the normalized maps** on the chain. -/
theorem p1hi_countable_goodC {Q : P1hhDat → Prop} (hQ : P1hiSmC C Q) (lab : Equiv.Perm (Fin 3))
    (w₀ w₁ : S2) :
    ∃ T : Set {D : P1hhDat // (P1hhOK C D ∧ Q D) ∧ D.lab = lab}, T.Countable ∧
      ∀ u ∈ p1hiGoodC (C.δ 0) w₀ w₁, ∃ D ∈ T, ⇑u ∈ p1hiCovC C D.1 := by
  have hd := C.hδ0
  have hd' : C.δ 0 ≤ 2 * Real.pi := (C.hδ 0).le
  have hst : P1csgStab C := by obtain ⟨e, hσ⟩ := hσ; exact p1corner_stab e hσ
  have he : ∀ (S : P1hdTw chain3.X) (y : (ntEuSc C) 0),
      S.act (p1hhU C y) = S.act fun z => p1NLoc.ex ⟨ntCentre3.fold z, ntocEta C y z⟩ :=
    fun S y => by unfold p1hhU; rw [hL]; rfl
  obtain ⟨r₁, hr₁, hQ⟩ := hQ
  refine p1hi_lindelof_tree C ntocStd_ntCentre3
    (fun D : {D : P1hhDat // (P1hhOK C D ∧ Q D) ∧ D.lab = lab} => p1hiCovC C D.1)
    (p1hiGoodC (C.δ 0) w₀ w₁) ?_ ?_ ?_
  · rintro u ⟨hreg, hm, hA0, hA1, hA2, -⟩
    exact ⟨hreg, hm, p1hi_appr_chain C hσ hreg hd hd' hm hA0 hA1 hA2⟩
  · rintro u ⟨-, -, -, -, -, -, -, -, a0, a1⟩ u' ⟨-, -, -, -, -, -, -, -, b0, b1⟩ i
    obtain ⟨e, hσ⟩ := hσ
    rw [hσ]
    change u (ntSig3 (Fin.cast e i)) = u' (ntSig3 (Fin.cast e i))
    generalize Fin.cast e i = j
    fin_cases j
    · exact a0.trans b0.symm
    · exact a1.trans b1.symm
  · rintro u ⟨hreg, hm, hA0, hA1, hA2, hl0, hl1, hval, -⟩ K hK
    obtain ⟨r₀, hr₀, hok⟩ := p1hi_ok_unifC C hL hst hreg hA0 hA1 hA2 hl0 hl1 hval hK
    have hr : 0 < min r₀ r₁ := lt_min hr₀ hr₁
    refine ⟨min r₀ r₁, hr, fun S hS y hy hu => ?_⟩
    obtain ⟨s₁, s₀, hs₀, hok⟩ := hok S hS y (hy.trans_le (min_le_left _ _)) ((he S y).trans hu) lab
    obtain ⟨s₂, hs₂, hq⟩ := hQ _ (hok _ s₀ hr hs₀ (min_le_left _ _) le_rfl) (min_le_right _ _)
    have hs : 0 < min s₀ s₂ := lt_min hs₀ hs₂
    exact ⟨⟨_, ⟨hok (min r₀ r₁) (min s₀ s₂) hr hs (min_le_left _ _) (min_le_left _ _),
      hq (min s₀ s₂) hs (min_le_right _ _) (min_le_left _ _)⟩, rfl⟩,
      fun y' hy' => ⟨y', hy', he S y'⟩⟩

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hL hσ in
/-- **Countably many charts for the stable maps on the chain of three spheres.**  Let `Q` be a
condition on the charts which holds for all small radii.  There is a countable set `𝒯` of charts
with `P1hhOK`, `Q` and a labelling `p1cdTau m`, such that every stable map of one of the types `chain m`
is isomorphic to an object over `a = (0, 0)` of a chart of `𝒯`. -/
theorem p1hi_countable_chain {Q : P1hhDat → Prop} (hQ : P1hiSmC C Q) :
    ∃ 𝒯 : Set P1hhDat, 𝒯.Countable ∧
      (∀ D ∈ 𝒯, P1hhOK C D ∧ (∃ m, D.lab = p1cdTau m) ∧ Q D) ∧
      ∀ {α : StableMap omS2 3 3 (C.δ 0)} {m : Fin 3}, P1hcForm (.chain m) α →
        ∃ D ∈ 𝒯, ∃ (h : P1hhOK C D) (q : p1hhO C hβ D), D.lab = p1cdTau m ∧ q.1.1 = 0 ∧
          Nonempty (α.Iso (p1hhObj h q)) := by
  choose T hT hTc using fun (m : Fin 3) (w₀ w₁ : S2) =>
    p1hi_countable_goodC C hL hσ hQ (p1cdTau m) w₀ w₁
  obtain ⟨W, hWc, hWd⟩ := exists_countable_dense S2
  refine ⟨⋃ m, ⋃ w₀ ∈ W, ⋃ w₁ ∈ W, Subtype.val '' T m w₀ w₁, countable_iUnion fun m =>
    hWc.biUnion fun w₀ _ => hWc.biUnion fun w₁ _ => (hT m w₀ w₁).image _, fun D hD' => ?_,
    fun {α m} hα => ?_⟩
  · simp only [mem_iUnion] at hD'
    obtain ⟨m, w₀, -, w₁, -, D', -, rfl⟩ := hD'
    exact ⟨D'.2.1.1, ⟨m, D'.2.2⟩, D'.2.1.2⟩
  obtain ⟨D₀, x₀, hd, U, ⟨F⟩⟩ := hα
  cases hd
  have hgh : ∀ v : Fin (chain3.k + 1), v ≠ 0 →
      (chain3Dom (p1cdTau m)).area omS2 U.u (NTSph.comp chain3.k v (pt 0)) = 0 := fun v hv =>
    U.ghost _ fun e => by
      have h1 := p1soK_eq'.1 e
      have h2 : NTSph.comp chain3.k v (pt 0) ∈ connectedComponent (NTSph.comp chain3.k 0 (pt 2)) :=
        h1 ▸ mem_connectedComponent
      rw [ntoc_connectedComponent_eq (T := chain3)] at h2
      obtain ⟨z, hz⟩ := h2
      have h3 := congrArg (fun y => (NTSph.proj chain3.k y).1) hz
      have h4 : (0 : Fin (chain3.k + 1)) = v :=
        (congrArg Prod.fst (NTSph.proj_comp chain3.k 0 z)).symm.trans
          (h3.trans (congrArg Prod.fst (NTSph.proj_comp chain3.k v (pt 0))))
      exact hv h4.symm
  obtain ⟨w₀, hw₀, w₁, hw₁, u', hu', f, hf⟩ := p1hi_norm_chain C.hδ0 (C.hδ 0).le hWd (p1cdTau m)
    U.reg U.matching ((p1so_area_congr_comp (X := chain3Dom (p1cdTau m))
      (p1hh_comp_congr 0 _ _)).trans U.main) (hgh 1 (by decide)) (hgh 2 (by decide))
  obtain ⟨⟨D, ⟨hOK, hq⟩, hlab⟩, hDT, y, hy, hu⟩ := hTc m w₀ w₁ u' hu'
  have hx := p1hi_memC hβ D hy
  obtain ⟨g1, g2⟩ := p1hhObj_dom_u_00 hOK ⟨_, hx⟩ rfl rfl
  obtain ⟨G⟩ := p1hi_iso_of (γ := U.toMap _) rfl HEq.rfl (g1.trans (congrArg chain3Dom hlab)) g2 f
    fun z => (congrFun hu z).trans (hf z)
  refine ⟨D, ?_, hOK, ⟨_, hx⟩, hlab, rfl, ⟨F.trans G⟩⟩
  simp only [mem_iUnion]
  exact ⟨m, w₀, hw₀, w₁, hw₁, _, hDT, rfl⟩

end Main

end GWMemoir
