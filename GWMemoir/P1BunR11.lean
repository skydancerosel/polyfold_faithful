import GWMemoir.P1BunR10
import GWMemoir.P1BunU14
import GWMemoir.P1NCa19

/-!
# The forms of the corner charts with `a₁ ≠ 0` in the one-node normal form

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), (4.18) (p. 116) and Theorem 1.12, for the corner charts `C_{s,j}` of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.  For `a₁ ≠ 0` the main sphere `A ∪ B` and the ghost `C` meet at the second node
with the parameter `a₂`, and the map on the two spheres is `W = p1bucG a₁ U`.

* `p1brc11_out_two`, `p1brc11_out_one`, `p1brc11_int_two`, `p1brc11_int_one`: the change of the
  model of an object;
* **`p1brc11_C_out`**: a form represented by `v` is `dM_κ` of the glued form of `Γ F`, with `F`
  anti-linear, represented by `v`;
* **`p1brc11_C_int`**: the converse, for the vector `ρ_a V`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The change of the model -/

section Model

variable {κ : p1Conf3} {a : ℂ} {W : twoSpheres.S → S2} {l : Fin 3 → Fin 3} {d : ℝ}
  {α α₁ : StableMap omS2 3 3 d} {Φ : Form E2 twoSpheres}

/-- `f^* (f⁻¹)^* ζ₀ = ζ₀` under a further isomorphism. -/
lemma p1brc11_pull {Y : NodalSurface 3} (N : Y.Iso α₁.dom) (f₀ : α₁.Iso α) {ζ : Form E2 α.dom}
    {ζ₀ : Form E2 α₁.dom} (e : ζ = f₀.symm.φ.pullbackForm ζ₀) :
    (N.trans f₀.φ).pullbackForm ζ = N.pullbackForm ζ₀ := by
  rw [NodalSurface.Iso.pullbackForm_trans, e]
  exact congrArg N.pullbackForm (pullbackForm_trans_symm f₀ ζ₀)

theorem p1brc11_out_two (ha : a = 0) {hz : P1NMarkAdm fun i => p1ncZ (l i)}
    (N : (p1NDomM _ hz).Iso α₁.dom) (hN : ∀ y : S22, α₁.u (N.φ y) = p1Mob κ (W y))
    (f₀ : α₁.Iso α) {ζ : Form E2 α.dom} {ζ₀ : Form E2 α₁.dom}
    (e : ζ = f₀.symm.φ.pullbackForm ζ₀)
    (h : ∀ y : S22, N.pullbackForm ζ₀ y = ((p1MobAut κ).d (W y)).comp (Φ y)) :
    P1brcOut κ a W l α Φ ζ :=
  ⟨fun _ => ⟨hz, N.trans f₀.φ, fun y => (f₀.comm (N.φ y)).trans (hN y), fun y => by
    rw [p1brc11_pull N f₀ e]; exact h y⟩, fun h' => absurd ha h'⟩

theorem p1brc11_out_one (ha : a ≠ 0) {hQ : Injective fun i => p1ncQ a (l i)}
    (N : (p1nmSph _ hQ).Iso α₁.dom)
    (hN : ∀ y : S2, α₁.u (N.φ y) = p1Mob κ (p1NGl stdCutoff a W y))
    (f₀ : α₁.Iso α) {ζ : Form E2 α.dom} {ζ₀ : Form E2 α₁.dom}
    (e : ζ = f₀.symm.φ.pullbackForm ζ₀)
    (h : ∀ y : S2, N.pullbackForm ζ₀ y =
      ((p1MobAut κ).d (p1NGl stdCutoff a W y)).comp (p1bucPf a W Φ y)) :
    P1brcOut κ a W l α Φ ζ :=
  ⟨fun h' => absurd h' ha, fun _ => ⟨hQ, N.trans f₀.φ, fun y => (f₀.comm (N.φ y)).trans (hN y),
    fun y => by rw [p1brc11_pull N f₀ e]; exact h y⟩⟩

theorem p1brc11_int_two (ha : a = 0) {hz : P1NMarkAdm fun i => p1ncZ (l i)}
    (N : (p1NDomM _ hz).Iso α₁.dom) (hN : ∀ y : S22, α₁.u (N.φ y) = p1Mob κ (W y))
    (f₀ : α.Iso α₁) {ζ : Form E2 α.dom} (hI : P1brcInt κ a W l α Φ ζ) (y : S22) :
    N.pullbackForm (f₀.symm.φ.pullbackForm ζ) y = ((p1MobAut κ).d (W y)).comp (Φ y) := by
  have h := hI.zero ha hz (N.trans f₀.symm.φ) (fun y => (f₀.symm.comm (N.φ y)).trans (hN y)) y
  rwa [NodalSurface.Iso.pullbackForm_trans] at h

theorem p1brc11_int_one (ha : a ≠ 0) {hQ : Injective fun i => p1ncQ a (l i)}
    (N : (p1nmSph _ hQ).Iso α₁.dom)
    (hN : ∀ y : S2, α₁.u (N.φ y) = p1Mob κ (p1NGl stdCutoff a W y))
    (f₀ : α.Iso α₁) {ζ : Form E2 α.dom} (hI : P1brcInt κ a W l α Φ ζ) (y : S2) :
    N.pullbackForm (f₀.symm.φ.pullbackForm ζ) y =
      ((p1MobAut κ).d (p1NGl stdCutoff a W y)).comp (p1bucPf a W Φ y) := by
  have h := hI.ne ha hQ (N.trans f₀.symm.φ) (fun y => (f₀.symm.comm (N.φ y)).trans (hN y)) y
  rwa [NodalSurface.Iso.pullbackForm_trans] at h

/-- Anti-linearity is transported by the isomorphisms. -/
lemma p1brc11_anti (f : α₁.Iso α) {ζ : Form E2 α.dom}
    (h : ∀ x, ζ x ∈ α.dom.antiLinearForms jStd (α.u x) x) (y : α₁.dom.S) :
    f.φ.pullbackForm ζ y ∈ α₁.dom.antiLinearForms jStd (α₁.u y) y := by
  have h' := f.φ.pullbackForm_mem jStd (h (f.φ.φ y))
  rw [f.comm y] at h'
  exact h'

end Model

/-! ## 2. The corner charts -/

section C

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

local notation "repC" => IsFormRep (A := D.CC.ntAtlas) (δ := D.CC.δ) (h0 := D.CC.h0)
  (hmono := D.CC.hmono)

variable {s : Fin 3} {j : Fin nC} {x : (p1gbΨ D In h322 (.C s j)).O}

lemma p1brc11_ob10 (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 = 0) :
    p1bz13ObC In h322 s j x = p1bucOb10 (In := In) (h322 := h322) (x := x) h1 :=
  p1CObj_of_10 _ _ _ h1 h2

lemma p1brc11_stable10 (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 = 0) :
    ∀ y, ((p1bucOb10 (In := In) (h322 := h322) (x := x) h1).dom.forgetMarked
        (p1cdLab (p1cdTau s))).IsUnstableComponent y →
      0 < (p1bucOb10 (In := In) (h322 := h322) (x := x) h1).dom.area omS2
        (p1bucOb10 (In := In) (h322 := h322) (x := x) h1).u y := by
  rw [← p1brc11_ob10 In h322 h1 h2]
  exact p1CObj_forget _ _ _ _

lemma p1brc11_u10 (h1 : x.down.1.1.1 ≠ 0) :
    (p1bucOb10 (In := In) (h322 := h322) (x := x) h1).u = (p1MobAut (D.κC s j)).φ ∘
      p1cgGl10 (p1byU (ntKEta D.CC x.down.1.2)) stdCutoff x.down.1.1.1 :=
  congrArg (fun L => p1CMap10 L (D.κC s j) stdCutoff x.down.1.1.1 (ntKEta D.CC x.down.1.2)) D.hL

lemma p1brc11_at10 (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 = 0) :
    p1byAt10 CF In h322 hrC s j x h1 h2 = p1bz13Eq (p1brc11_ob10 In h322 h1 h2)
      (p1bz13Map (p1brc11_u10 In h322 h1) (p1bucCP10 CF In h322 hrC x h1 h2)) := rfl

lemma p1brc11_rep10 (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 = 0)
    {v : (p1bcCB CF In h322 s j).rep.L x} {ζ : Form E2 (p1bz7Ob D (.C s j) x).dom}
    {NF : P1GBNFit D} {TF : P1GBTFit D} (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF)
    (hrT : ∀ j, D.rT j ≤ p1bwTRad TF) :
    (p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) x).Rep v ζ ↔ (p1byAt10 CF In h322 hrC s j x h1 h2).Rep v ζ := by
  have h0 : ¬ x.down.1.1 = 0 := fun h => h1 (congrArg Prod.fst h)
  have e1 : p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) x = p1byCor CF In h322 hrC s j x h0 := dif_neg h0
  rw [e1]
  have e2 : (p1byCor CF In h322 hrC s j x h0).Rep v ζ =
      (if h1 : x.down.1.1.1 = 0 then
        if h2 : x.down.1.1.2 = 0 then absurd (Prod.ext h1 h2) h0
        else p1byAt01 CF In h322 hrC s j x h1 h2
      else if h2 : x.down.1.1.2 = 0 then p1byAt10 CF In h322 hrC s j x h1 h2
        else p1byAt11 CF In h322 hrC s j x h1 h2 :
        P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x)
          (p1bz13JC CF In h322 s j x) (p1bz13ObC In h322 s j x).dom
            (p1bz13ObC In h322 s j x).u).Rep v ζ := rfl
  rw [e2, dif_neg h1, dif_pos h2]

/-- The model over `(a₁, 0)`. -/
lemma p1brc11_iso10 (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 = 0) :
    ∃ (hz : P1NMarkAdm fun i => p1ncZ (p1cdTau s i))
      (N : (p1NDomM _ hz).Iso ((p1bucOb10 (In := In) (h322 := h322) (x := x) h1).forgetMarked
        (p1cdLab (p1cdTau s)) (p1brc11_stable10 In h322 h1 h2)).dom),
      (∀ y : S22, N.φ y = y) ∧ ∀ ζ₀ : Form E2 twoSpheres, N.pullbackForm ζ₀ = ζ₀ := by
  have hm : ∀ i, p1ncZ (p1cdTau s i) =
      p1cdZ10 (nodeSa_c x.down.1.1.1) (p1cdLab (p1cdTau s) i) := fun i => by
    rw [p1cdLab_apply]
    generalize p1cdTau s i = j
    fin_cases j <;> rfl
  have hz := p1ncZ_adm (p1cdTau s).surjective
  refine ⟨hz, ⟨Diffeomorph.refl _ _ _, ?_, hm, ?_⟩, fun y => rfl, fun ζ₀ => ?_⟩
  · exact (NodalSurface.Iso.refl (p1NDomM _ hz)).holo
  · exact (NodalSurface.Iso.refl (p1NDomM _ hz)).nodes
  · exact NodalSurface.Iso.pullbackForm_of_eq_id (NodalSurface.Iso.refl (p1NDomM _ hz))
      (fun _ => rfl) ζ₀

/-- The model over `(a₁, a₂)`. -/
lemma p1brc11_iso11 (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0) :
    ∃ (hQ : Injective fun i => p1ncQ x.down.1.1.2 (p1cdTau s i))
      (N : (p1nmSph _ hQ).Iso ((p1bvObC In h322 h1 h2).forgetMarked (p1cdLab (p1cdTau s))
        (p1bvObC_stable In h322 h1 h2)).dom),
      (∀ y : S2, N.φ y = y) ∧ ∀ ζ₀ : Form E2 sphere3, N.pullbackForm ζ₀ = ζ₀ := by
  have hm : ∀ i, p1ncQ x.down.1.1.2 (p1cdTau s i) =
      p1cdW (nodeSa_c x.down.1.1.1) (nodeSa_c x.down.1.1.2) (p1cdLab (p1cdTau s) i) := fun i => by
    rw [p1cdLab_apply, p1cdW, p1cdV_lab]
    obtain ⟨p1, p2⟩ := p1cc_V_eq (c := nodeSa_c x.down.1.1.2)
    generalize p1cdTau s i = j
    fin_cases j
    · exact p1.symm
    · exact p2.symm
    · exact nodeSa_chi_symm_one.symm
  have hinj := (p1cdW_injective (p1cdPar_c h1 (p1co_half₁ (p1cuPt x.down)))
    (p1cdPar_c h2 (p1co_half₂ (p1cuPt x.down)))).comp (p1cdLab (p1cdTau s)).injective
  have hQ : Injective fun i => p1ncQ x.down.1.1.2 (p1cdTau s i) := fun i j e =>
    hinj ((hm i).symm.trans (Eq.trans e (hm j)))
  refine ⟨hQ, ⟨Diffeomorph.refl _ _ _, ?_, hm, ?_⟩, fun y => rfl, fun ζ₀ => ?_⟩
  · exact (NodalSurface.Iso.refl (p1nmSph _ hQ)).holo
  · exact (NodalSurface.Iso.refl (p1nmSph _ hQ)).nodes
  · exact NodalSurface.Iso.pullbackForm_of_eq_id (NodalSurface.Iso.refl (p1nmSph _ hQ))
      (fun _ => rfl) ζ₀

variable {NF : P1GBNFit D} {TF : P1GBTFit D} (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF)
  (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)

/-- **The forms of `C_{s,j}` over `a₁ ≠ 0`** in the one-node normal form. -/
theorem p1brc11_C_out (h1 : x.down.1.1.1 ≠ 0) {v : (p1bcCB CF In h322 s j).rep.L x}
    {ζ : Form E2 (p1bz7Ob D (.C s j) x).dom}
    (hv : (p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) x).Rep v ζ) :
    (∀ y, ζ y ∈ (p1bz7Ob D (.C s j) x).dom.antiLinearForms jStd
      ((p1bz7Ob D (.C s j) x).u y) y) ∧
    ∃ F : Form E2 chain3.X, IsAntiOff jStd chain3.X ntCentre3.fold F ∧
      repC F (v.1.down : (ntFib D.CC) 0).1 ∧
      P1brcOut (D.κC s j) x.down.1.1.2 (p1brcWC D.CC x.down.1) (p1cdTau s) (p1bz7Ob D (.C s j) x)
        (p1brcFC D.CC x.down.1 F) ζ := by
  have hrefl : (StableMap.Iso.refl (p1bz7Ob D (.C s j) x)).symm.φ.pullbackForm ζ = ζ :=
    NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ζ
  by_cases h2 : x.down.1.1.2 = 0
  · have hv1 := (p1brc11_rep10 CF In h322 hrC h1 h2 hrN hrT).1 hv
    rw [p1brc11_at10] at hv1
    obtain ⟨f₀, ζ₀, h, e⟩ := p1bvEq_out (p1brc11_ob10 In h322 h1 h2) (p1brc11_u10 In h322 h1) _
      (p1CObj_forget _ _ _ _) (p1brc11_stable10 In h322 h1 h2) hv1
      (StableMap.Iso.refl (p1bz7Ob D (.C s j) x))
    obtain ⟨hz, F, hF, hr, eF⟩ := (p1buc14_10 CF In h322 hrC x h1 h2).1 v ζ₀ h
    have e' := hrefl.symm.trans e
    refine ⟨?_, F, hF, hr, ?_⟩
    · rw [e']
      refine p1brc11_anti f₀.symm fun y => ?_
      exact (congrArg (fun U : S22 → S2 => ζ₀ y ∈ twoSpheres.antiLinearForms jStd (U y) y)
        (p1brc11_u10 In h322 h1)).mpr (hz y)
    · obtain ⟨hz₀, N, hN, hNp⟩ := p1brc11_iso10 In h322 h1 h2
      refine p1brc11_out_two h2 N (fun y => ?_) f₀ e' fun y => ?_
      · exact (congrArg (p1bucOb10 (In := In) (h322 := h322) (x := x) h1).u (hN y)).trans
          (congrFun (p1brc11_u10 In h322 h1) y)
      · exact (congrFun (hNp ζ₀) y).trans (congrFun eF y)
  · have hv1 := (p1bvC_rep_ne CF In h322 hrC h1 h2 hrN hrT).1 hv
    rw [p1bvCP_eq] at hv1
    obtain ⟨f₀, ζ₀, h, e⟩ := p1bvEq_out (p1bvObC_eq In h322 h1 h2) (p1bvCP_u In h322 h1 h2) _
      (p1CObj_forget _ _ _ _) (p1bvObC_stable In h322 h1 h2) hv1
      (StableMap.Iso.refl (p1bz7Ob D (.C s j) x))
    obtain ⟨hz, F, hF, hr, eF⟩ := (p1buc14_11 CF In h322 hrC x h1 h2).1 v ζ₀ h
    have e' := hrefl.symm.trans e
    refine ⟨?_, F, hF, hr, ?_⟩
    · rw [e']
      refine p1brc11_anti f₀.symm fun y => ?_
      exact (congrArg (fun U : S2 → S2 => ζ₀ y ∈ sphere3.antiLinearForms jStd (U y) y)
        (p1bvCP_u In h322 h1 h2)).mpr (hz y)
    · obtain ⟨hQ, N, hN, hNp⟩ := p1brc11_iso11 In h322 h1 h2
      refine p1brc11_out_one h2 N (fun y => ?_) f₀ e' fun y => ?_
      · exact (congrArg (p1bvObC In h322 h1 h2).u (hN y)).trans
          (congrFun (p1bvCP_u In h322 h1 h2) y)
      · exact (congrFun (hNp ζ₀) y).trans (congrFun eF y)

/-- **The converse**, for the vector `ρ_a V`. -/
theorem p1brc11_C_int (h1 : x.down.1.1.1 ≠ 0) {v : (p1bcCB CF In h322 s j).rep.L x}
    {ζ : Form E2 (p1bz7Ob D (.C s j) x).dom} {V : (ntFib D.CC) 0} {F : Form E2 chain3.X}
    (hv : (v.1.down : (ntFib D.CC) 0) = p1b3Rho D.CC (p1bcCL D.CC 0 x.down.1).1 0 V)
    (hr : repC F V.1)
    (hz : ∀ y, ζ y ∈ (p1bz7Ob D (.C s j) x).dom.antiLinearForms jStd
      ((p1bz7Ob D (.C s j) x).u y) y)
    (hI : P1brcInt (D.κC s j) x.down.1.1.2 (p1brcWC D.CC x.down.1) (p1cdTau s)
      (p1bz7Ob D (.C s j) x) (p1brcFC D.CC x.down.1 F) ζ) :
    (p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) x).Rep v ζ := by
  have hrefl : (StableMap.Iso.refl (p1bz7Ob D (.C s j) x)).symm.φ.pullbackForm ζ = ζ :=
    NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ζ
  by_cases h2 : x.down.1.1.2 = 0
  · refine (p1brc11_rep10 CF In h322 hrC h1 h2 hrN hrT).2 ?_
    rw [p1brc11_at10]
    refine (congrArg _ hrefl).mp (p1bvEq_into (p1brc11_ob10 In h322 h1 h2)
      (p1brc11_u10 In h322 h1) (p1bucCP10 CF In h322 hrC x h1 h2) (p1CObj_forget _ _ _ _)
      (p1brc11_stable10 In h322 h1 h2) (fun f₀ => ?_) (StableMap.Iso.refl (p1bz7Ob D (.C s j) x)))
    obtain ⟨hz₀, N, hN, hNp⟩ := p1brc11_iso10 In h322 h1 h2
    have hA := p1brc11_int_two h2 N (fun y => (congrArg (p1bucOb10 (In := In) (h322 := h322)
      (x := x) h1).u (hN y)).trans (congrFun (p1brc11_u10 In h322 h1) y)) f₀ hI
    have e : (f₀.symm.φ.pullbackForm ζ : Form E2 twoSpheres) = p1bucM (D.κC s j)
        (p1cgGl10 (p1byU (ntKEta D.CC x.down.1.2)) stdCutoff x.down.1.1.1)
          (p1bucGf x.down.1.1.1 (p1byU (ntKEta D.CC x.down.1.2))
            (p1bucL (ntKEta D.CC x.down.1.2) F)) :=
      funext fun y => (congrFun (hNp _) y).symm.trans (hA y)
    have hz' := fun y : S22 => (congrArg (fun U : S22 → S2 =>
      (f₀.symm.φ.pullbackForm ζ : Form E2 twoSpheres) y ∈ twoSpheres.antiLinearForms jStd (U y) y)
        (p1brc11_u10 In h322 h1)).mp (p1brc11_anti f₀.symm hz y)
    rw [e] at hz'
    exact (congrArg (fun q : Form E2 twoSpheres => (p1bucCP10 CF In h322 hrC x h1 h2).Rep v q)
      e).mpr ((p1buc14_10 CF In h322 hrC x h1 h2).2 v V F hv hr hz')
  · refine (p1bvC_rep_ne CF In h322 hrC h1 h2 hrN hrT).2 ?_
    rw [p1bvCP_eq]
    refine (congrArg _ hrefl).mp (p1bvEq_into (p1bvObC_eq In h322 h1 h2)
      (p1bvCP_u In h322 h1 h2) (p1bvCP CF In h322 hrC h1 h2) (p1CObj_forget _ _ _ _)
      (p1bvObC_stable In h322 h1 h2) (fun f₀ => ?_) (StableMap.Iso.refl (p1bz7Ob D (.C s j) x)))
    obtain ⟨hQ, N, hN, hNp⟩ := p1brc11_iso11 In h322 h1 h2
    have hA := p1brc11_int_one h2 N (fun y => (congrArg (p1bvObC In h322 h1 h2).u (hN y)).trans
      (congrFun (p1bvCP_u In h322 h1 h2) y)) f₀ hI
    have e : (f₀.symm.φ.pullbackForm ζ : Form E2 sphere3) = p1bucM (X := sphere3) (D.κC s j)
        (p1cgGl11 (p1byU (ntKEta D.CC x.down.1.2)) stdCutoff x.down.1.1.1 x.down.1.1.2)
          (p1bucGl x.down.1.1.1 x.down.1.1.2 (p1byU (ntKEta D.CC x.down.1.2))
            (p1bucL (ntKEta D.CC x.down.1.2) F)) :=
      funext fun y => (congrFun (hNp _) y).symm.trans (hA y)
    have hz' := fun y : S2 => (congrArg (fun U : S2 → S2 =>
      (f₀.symm.φ.pullbackForm ζ : Form E2 sphere3) y ∈ sphere3.antiLinearForms jStd (U y) y)
        (p1bvCP_u In h322 h1 h2)).mp (p1brc11_anti f₀.symm hz y)
    rw [e] at hz'
    exact (congrArg (fun q : Form E2 sphere3 => (p1bvCP CF In h322 hrC h1 h2).Rep v q)
      e).mpr ((p1buc14_11 CF In h322 hrC x h1 h2).2 v V F hv hr hz')

end C

end GWMemoir
