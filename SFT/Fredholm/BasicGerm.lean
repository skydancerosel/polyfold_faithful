import SFT.Fredholm.SmoothInverses
import SFT.Fredholm.ContractionForm
import Polyfold.Chapter3.BasicGermCriterionGeneral
import Polyfold.Chapter6.CubeGerms

/-!
# A section with a family of linearizations over the gluing parameters is conjugate to a basic germ

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definitions 3.1.7 and 3.1.11, Theorem 3.7.1; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179,
§4.4 and §4.5 (Propositions 4.23 and 4.25); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 11.3 (stated there without proof).

Let `f(b, x)` be sc-smooth near `0` for `b` in a partial quadrant `C̃` (the gluing parameters) and `x ∈ E`; all the other parameters are contained in `E`. Let `S_b : E → F` be a family with
`HasSmoothInverses`: here one neighbourhood of `b = 0` serves for all levels. Suppose that on every level `m`

`‖f(b, x) - f(b, x') - S_b (x - x')‖_m ≤ ε ‖x - x'‖_m` for `b`, `x`, `x'` near `0`,

where the neighbourhood depends on `ε` and on `m` (`Contracts`). Then `f - f(0)` is conjugate to a basic germ. The operators `S_b` need not be the linearizations of `f`: it suffices that they differ from them by operators which tend to
`0` in the norm of every level for `b → 0`. So only the parameters which act on the maps by translations of the argument have to be among the `b`.

* `isConjugateToBasicGerm_of_family`: in the coordinates `P ⊕ X → Q ⊕ Y`.
* **`HasSmoothInverses.isConjugateToBasicGerm`**: the theorem.
* **`IsConstFamily.isConjugateToBasicGerm`**: for the families `S_b(c, x) = T_b x + Z x + K_b c + R_b(c, x)`.
* `Contracts.congr_family`: `S_b` may be changed by operators which tend to `0` in the norm.
* **`IsConjugateToBasicGerm.of_strongBundleIso`**: the conclusion is invariant under strong bundle isomorphisms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Topology Filter Set Function Metric Polyfold
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Fredholm

/-! ## 1. In the coordinates `P ⊕ X → Q ⊕ Y` -/

section Coordinates

variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {X Y : ScBanach} {Ct : Set P}
  {U : Set ((ScBanach.paramProd P X) 0)} {f : (ScBanach.paramProd P X) 0 → (ScBanach.paramProd Q Y) 0} {L : P → ScIso X Y}

/-- **The estimate for `f` along `X` with respect to the operators `L(b)`.** -/
def FamilyEstimate (Ct : Set P) (f : (ScBanach.paramProd P X) 0 → (ScBanach.paramProd Q Y) 0) (L : P → ScIso X Y) : Prop :=
  ∀ m : ℕ, ∀ ε > 0, ∃ r > 0, ∀ b ∈ Ct, ‖b‖ < r → ∀ w w' : X m, ‖w‖ < r → ‖w'‖ < r →
    ‖(levelMap (E := ScBanach.paramProd P X) (F := ScBanach.paramProd Q Y) f m (b, w)).2 - (levelMap (E := ScBanach.paramProd P X) (F := ScBanach.paramProd Q Y) f m (b, w')).2 - L b m (w - w')‖ ≤ ε * ‖w - w'‖

/-- `x ↦ x - L(b)⁻¹ P (f(b, x) - f(0))` is a contraction near `0` on every level, with every constant `ε`. -/
theorem contraction_of_family (hU : IsRelOpenInQuadrant (ScBanach.paramProd P X) (Ct ×ˢ univ) U) (h0 : (0 : (ScBanach.paramProd P X) 0) ∈ U) (hf : IsScSmooth U f)
    {Vo : Set P} (hVo : IsOpen Vo) (hVo0 : (0 : P) ∈ Vo) (hc : ∀ m, ∃ c > 0, ∀ b ∈ Vo ∩ Ct, ∀ h : X m, c * ‖h‖ ≤ ‖L b m h‖) (h3 : FamilyEstimate Ct f L) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ r > 0, ∀ a ∈ Ct, ‖a‖ < r → ∀ w w' : X m, ‖w‖ < r → ‖w'‖ < r → ((a, w) : P × X m) ∈ (ScBanach.paramProd P X).lvlSet (U ∩ Vo ×ˢ univ) m ∧
      ‖levelB (contrMap358 L f) m (a, w) - levelB (contrMap358 L f) m (a, w')‖ ≤ ε * ‖w - w'‖ := by
  obtain ⟨c, hc0, hcm⟩ := hc m
  obtain ⟨r₃, hr₃, h3'⟩ := h3 m (c * ε) (by positivity)
  obtain ⟨O, hO, hUO⟩ := hU.relOpen
  have h0O : (0 : (ScBanach.paramProd P X) 0) ∈ O := (hUO ▸ h0).1
  have hW : IsOpen (((ScBanach.paramProd P X).toBase m) ⁻¹' (O ∩ Vo ×ˢ univ)) := (hO.inter (hVo.prod isOpen_univ)).preimage ((ScBanach.paramProd P X).toBase m).continuous
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 hW 0 (by rw [mem_preimage, map_zero]; exact ⟨h0O, hVo0, mem_univ _⟩)
  have hmem : ∀ a ∈ Ct, ‖a‖ < ρ → ∀ z : X m, ‖z‖ < ρ → ((a, z) : P × X m) ∈ (ScBanach.paramProd P X).lvlSet (U ∩ Vo ×ˢ univ) m := fun a ha har z hz => by
    have h1 := hρW (show ((a, z) : P × X m) ∈ ball (0 : (ScBanach.paramProd P X) m) ρ by rw [mem_ball_zero_iff, Prod.norm_def]; exact max_lt har hz)
    rw [mem_preimage, ScBanach.paramProd_toBase] at h1
    rw [ScBanach.mem_lvlSet, ScBanach.paramProd_toBase, hUO]
    exact ⟨⟨h1.1, ha, mem_univ _⟩, h1.2⟩
  refine ⟨min r₃ ρ, lt_min hr₃ hρ, fun a ha har w w' hw hw' => ?_⟩
  have k1 := hmem a ha (har.trans_le (min_le_right _ _)) w (hw.trans_le (min_le_right _ _))
  have k2 := hmem a ha (har.trans_le (min_le_right _ _)) w' (hw'.trans_le (min_le_right _ _))
  refine ⟨k1, ?_⟩
  have haV : a ∈ Vo ∩ Ct := ⟨by have := k1; rw [ScBanach.mem_lvlSet, ScBanach.paramProd_toBase] at this; exact this.2.1, ha⟩
  have u1 : ((a, w) : P × X m) ∈ (ScBanach.paramProd P X).lvlSet U m := by rw [ScBanach.lvlSet_inter] at k1; exact k1.1
  have u2 : ((a, w') : P × X m) ∈ (ScBanach.paramProd P X).lvlSet U m := by rw [ScBanach.lvlSet_inter] at k2; exact k2.1
  rw [levelB, levelB, levelMap_contrMap358 hf h0 u1, levelMap_contrMap358 hf h0 u2]
  have e : ∀ (u u' : X m) (A A' C : Y m), u - (L a m).symm (A - C) - (u' - (L a m).symm (A' - C)) = (L a m).symm (L a m (u - u') - (A - A')) := by
    intro u u' A A' C
    simp only [map_sub, ContinuousLinearEquiv.symm_apply_apply]
    abel
  rw [e]
  refine (norm_symm_le hc0 (hcm a haV) _).trans ?_
  rw [norm_sub_rev, inv_mul_le_iff₀ hc0, ← mul_assoc]
  exact h3' a ha (har.trans_le (min_le_left _ _)) w w' (hw.trans_le (min_le_left _ _)) (hw'.trans_le (min_le_left _ _))

/-- **The conjugation to a basic germ in coordinates.** As `theorem_3_7_1_of_family`, but the operators `L(b)` need not be the derivatives `P D₂f(b, 0)|_X`; the estimate for `f` with respect to the family `L` is assumed. -/
theorem isConjugateToBasicGerm_of_family (hC : IsPartialQuadrant (ScBanach.const P) Ct) (hU : IsRelOpenInQuadrant (ScBanach.paramProd P X) (Ct ×ˢ univ) U)
    (h0 : (0 : (ScBanach.paramProd P X) 0) ∈ U) (hf : IsScSmooth U f) {Vo : Set P} (hVo : IsOpen Vo) (hVo0 : (0 : P) ∈ Vo) (hc : ∀ m, ∃ c > 0, ∀ b ∈ Vo ∩ Ct, ∀ h : X m, c * ‖h‖ ≤ ‖L b m h‖)
    (hLsm : IsScSmooth (E := ScBanach.paramProd P X) (F := Y) ((Vo ∩ Ct) ×ˢ univ) (famMap L)) (hLinv : IsScSmooth (E := ScBanach.paramProd P Y) (F := X) ((Vo ∩ Ct) ×ˢ univ) (famInv L))
    (h3 : FamilyEstimate Ct f L) : IsConjugateToBasicGerm (U ∩ Vo ×ˢ univ) (shiftedGerm f) := by
  have hU' : IsRelOpenInQuadrant (ScBanach.paramProd P X) (Ct ×ˢ univ) (U ∩ Vo ×ˢ univ) := hU.inter_isOpen (hVo.prod isOpen_univ)
  have h0' : (0 : (ScBanach.paramProd P X) 0) ∈ U ∩ Vo ×ˢ univ := ⟨h0, hVo0, mem_univ _⟩
  have hUC : U ⊆ Ct ×ˢ univ := by obtain ⟨O, -, rfl⟩ := hU.relOpen; exact inter_subset_right
  have hU'O : ∀ u ∈ U ∩ Vo ×ˢ univ, u.1 ∈ Vo ∩ Ct := fun u hu => ⟨hu.2.1, (hUC hu.1).1⟩
  have hCq : IsQuadrantLike (ScBanach.paramProd P X) (Ct ×ˢ univ) := (hC.prod_univ X).isQuadrantLike
  have hU'd := hU'.isScDomain
  have hΦ := fiberIsoMap_isStrongBundleIso (Q := Q) (Z := X) hC hVo hU' hU'O hLsm hLinv
  have hfU' : IsScSmooth (U ∩ Vo ×ˢ univ) f := hf.of_subset hU'd inter_subset_left
  have hconst : IsScSmooth (U ∩ Vo ×ˢ univ) fun _ : (ScBanach.paramProd P X) 0 => f 0 := by
    have := IsScSmooth.comp hU'd hU.isScDomain hf ((ScOperator.zero (ScBanach.paramProd P X) (ScBanach.paramProd P X)).isScSmooth hU'd)
      (fun x _ => show (ScOperator.zero (ScBanach.paramProd P X) (ScBanach.paramProd P X)) 0 x ∈ U from h0)
    exact this.congr hU'd fun _ _ => rfl
  have hh : IsScSmooth (U ∩ Vo ×ˢ univ) fun x => f x - f 0 := hfU'.sub hU'd hconst
  have hh2 : IsScSmooth (F := Y) (U ∩ Vo ×ˢ univ) fun x => (f x - f 0).2 := hh.snd hU'd
  have hpair : IsScSmooth (F := ScBanach.paramProd P Y) (U ∩ Vo ×ˢ univ) (scPair ((ScBanach.fstOp (ScBanach.const P) X) 0) fun x => (f x - f 0).2) :=
    ((ScBanach.fstOp (ScBanach.const P) X).isScSmooth hU'd).scPair hU'd hh2
  have hinv : IsScSmooth (F := X) (U ∩ Vo ×ˢ univ) (famInv L ∘ scPair ((ScBanach.fstOp (ScBanach.const P) X) 0) fun x => (f x - f 0).2) :=
    IsScSmooth.comp hU'd (isRelOpenInQuadrant_param hC hVo Y).isScDomain hLinv hpair fun x hx => ⟨hU'O x hx, mem_univ _⟩
  have hk : IsScSmooth (U ∩ Vo ×ˢ univ) (pushGerm358 L f) := ((hh.fst hU'd).scPair hU'd hinv).congr hU'd fun _ _ => rfl
  have hB : IsScSmooth (U ∩ Vo ×ˢ univ) (contrMap358 L f) := (((ScBanach.sndOp (ScBanach.const P) X).isScSmooth hU'd).sub hU'd hinv).congr hU'd fun _ _ => rfl
  have hbasic : IsBasicGerm Ct (ScNbhdGerm.ofSet hU'.relOpen h0') (pushGerm358 L f) (contrMap358 L f) :=
    { isScSmooth := hk.isScSmoothGerm hCq hU'.relOpen h0'
      f_zero := by simp [pushGerm358]
      snd_eq := fun x _ => pushGerm358_snd x
      contraction :=
        { isSc0 := (hB.isScSmoothGerm hCq hU'.relOpen h0') 0
          B_zero := by
            show (0 : X 0) - (L 0 0).symm (f ((0, 0) : (ScBanach.paramProd P X) 0) - f 0).2 = 0
            have e : ((0, 0) : (ScBanach.paramProd P X) 0) = 0 := rfl
            rw [e, sub_self, Prod.snd_zero, map_zero, sub_zero]
          contraction := fun ε hε m => contraction_of_family hU h0 hf hVo hVo0 hc h3 hε m } }
  exact ⟨P, Q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, X, Ct, U ∩ Vo ×ˢ univ, fiberIsoMap (Q := Q) X fun b => (L b).symm,
    fiberIsoMap X L, ScNbhdGerm.ofSet hU'.relOpen h0', pushGerm358 L f, contrMap358 L f, hC, hU', hΦ, rfl, fun u hu => hu, hbasic, Eventually.of_forall fun u _ => rfl⟩

end Coordinates

/-! ## 2. The theorem -/

section Main

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {E F : ScBanach} {Ct : Set G}

/-- The projection onto the second summand of an sc-splitting, in the coordinates `splitScIso`. -/
lemma projOp_eq_splitScIso {C Y : Submodule ℝ (F 0)} (h : F.IsScSplitting C Y) [FiniteDimensional ℝ C] (hC : C ≤ F.smooth) (m : ℕ) (y : F m) :
    ScBanach.IsScSplitting.projOp h.symm m y = (ScBanach.splitScIso hC h m y).2 := by
  have h1 : (ScBanach.splitScIso hC h m).symm (ScBanach.splitScIso hC h m y) = y := ContinuousLinearEquiv.symm_apply_apply _ _
  have h2 : (ScBanach.splitScIso hC h m y).2.1 + ScBanach.liftB hC m (ScBanach.splitScIso hC h m y).1 = y := (add_comm _ _).trans h1
  refine (congrArg _ h2.symm).trans ?_
  exact ScBanach.IsScSplitting.proj_add h.symm m (ScBanach.splitScIso hC h m y).2.2 (by rw [ScBanach.mem_levelSub, ScBanach.toBase_liftB]; exact Subtype.coe_prop _)

/-- The coordinates `G ⊕ E ≅ (G ⊕ K) ⊕ X` of an sc-splitting `E = K ⊕ X`. -/
def paramSplit (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {K X : Submodule ℝ (E 0)} (h : E.IsScSplitting K X) [FiniteDimensional ℝ K] (hK : K ≤ E.smooth) :
    ScIso (ScBanach.paramProd G E) (ScBanach.paramProd (G × K) (E.ofSubspace h.2.1)) where
  lvl m := ((ContinuousLinearEquiv.refl ℝ G).prodCongr (ScBanach.splitScIso hK h m)).trans (ContinuousLinearEquiv.prodAssoc ℝ G K ((E.ofSubspace h.2.1) m)).symm
  incl_comm m x := by
    have e := (ScBanach.splitScIso hK h).incl_comm m x.2
    have e1 : (ScBanach.splitScIso hK h (m + 1) x.2).1 = (ScBanach.splitScIso hK h m (E.incl m x.2)).1 := congrArg Prod.fst e
    have e2 : (E.ofSubspace h.2.1).incl m (ScBanach.splitScIso hK h (m + 1) x.2).2 = (ScBanach.splitScIso hK h m (E.incl m x.2)).2 := congrArg Prod.snd e
    exact Prod.ext (Prod.ext rfl e1) e2

lemma paramSplit_symm {K X : Submodule ℝ (E 0)} (h : E.IsScSplitting K X) [FiniteDimensional ℝ K] (hK : K ≤ E.smooth) (m : ℕ) (b : G) (k : K) (w : (E.ofSubspace h.2.1) m) :
    (paramSplit G h hK m).symm (((b, k), w) : (G × K) × (E.ofSubspace h.2.1) m) = (b, ScBanach.liftB hK m k + (show E.levelSub X m from w).1) := rfl

/-- The level maps of a map in other coordinates. -/
lemma levelMap_scIsoConjMap {E E' F F' : ScBanach} (S : ScIso E E') (T : ScIso F F') {U : Set (E 0)} {f : E 0 → F 0} (hf : IsScSmooth U f) {m : ℕ} {p : E' m} (hp : (S m).symm p ∈ E.lvlSet U m) :
    levelMap (scIsoConjMap S T f) m p = T m (levelMap f m ((S m).symm p)) := by
  apply levelMap_eq_of_toBase_eq
  rw [T.toBase_comm, hf.isSc1.isSc0.toBase_levelMap hp, ScIso.symm_toBase_comm]; rfl

/-- **The conjugation to a basic germ.** Let `C̃` be a partial quadrant in a space `G` of finite dimension, `f : G ⊕ E ⊇ U → F` sc-smooth, `S_b : E → F` a family with `HasSmoothInverses`, and let the estimate
`‖f(b, x) - f(b, x') - S_b (x - x')‖_m ≤ ε ‖x - x'‖_m` hold near `0` on every level, on a neighbourhood which depends on `ε` and `m`. Then `f - f(0)` is conjugate to a basic germ. The constant section `f(0)` is
an sc⁺-section, since `f(0)` is a smooth point. -/
theorem HasSmoothInverses.isConjugateToBasicGerm (hCt : IsPartialQuadrant (ScBanach.const G) Ct) (h0 : (0 : G) ∈ Ct) {S : G → ScOperator E F} (hS : HasSmoothInverses Ct S)
    {U : Set ((ScBanach.paramProd G E) 0)} (hU : IsRelOpenInQuadrant (ScBanach.paramProd G E) (Ct ×ˢ univ) U) (h0U : (0 : (ScBanach.paramProd G E) 0) ∈ U)
    {f : (ScBanach.paramProd G E) 0 → F 0} (hf : IsScSmooth U f)
    (hc : ∀ m, Contracts (fun (b : ↥Ct) (x : E m) => levelMap (E := ScBanach.paramProd G E) (F := F) f m (b.1, x)) (fun b => S b m) ⟨0, h0⟩) :
    ∃ V : Set ((ScBanach.paramProd G E) 0), IsOpen V ∧ (0 : (ScBanach.paramProd G E) 0) ∈ V ∧ IsConjugateToBasicGerm (U ∩ V) fun u => f u - f 0 := by
  obtain ⟨⟨s⟩, hS⟩ := hS
  obtain ⟨Vo, L, hVo, hVo0, a1, a2, a3, a4⟩ := hS s
  have := s.finite_K
  have := s.finite_C
  have hK : s.K ≤ E.smooth := (E.proposition_1_1_7_iff s.K).1 s.splitE.1
  have hC : s.C ≤ F.smooth := (F.proposition_1_1_7_iff s.C).1 s.splitF.1
  set Θ := paramSplit G s.splitE hK with hΘ
  set T := ScBanach.splitScIso hC s.splitF with hT
  have hQ : IsPartialQuadrant (ScBanach.const (G × s.K)) (Ct ×ˢ (univ : Set s.K)) := hCt.const_prod (isPartialQuadrant_univ _)
  have hpre : (Θ 0).symm ⁻¹' (Ct ×ˢ (univ : Set (E 0))) = (Ct ×ˢ (univ : Set s.K)) ×ˢ (univ : Set ((E.ofSubspace s.splitE.2.1) 0)) := by
    ext ⟨⟨b, k⟩, w⟩
    exact ⟨fun h => ⟨⟨h.1, mem_univ _⟩, mem_univ _⟩, fun h => ⟨h.1.1, mem_univ _⟩⟩
  have hU' : IsRelOpenInQuadrant (ScBanach.paramProd (G × s.K) (E.ofSubspace s.splitE.2.1)) ((Ct ×ˢ (univ : Set s.K)) ×ˢ univ) ((Θ 0).symm ⁻¹' U) := by
    obtain ⟨O, hO, hUO⟩ := hU.relOpen
    exact ⟨hQ.prod_univ _, (Θ 0).symm ⁻¹' O, hO.preimage (Θ 0).symm.continuous, by rw [hUO, preimage_inter, hpre]⟩
  have h0' : (0 : (ScBanach.paramProd (G × s.K) (E.ofSubspace s.splitE.2.1)) 0) ∈ (Θ 0).symm ⁻¹' U := by rw [mem_preimage, map_zero]; exact h0U
  have hg := isScSmooth_conjMap Θ T hU.isScDomain hU'.isScDomain hf
  -- the family `L`, over `G ⊕ K`
  let L' : G × s.K → ScIso (E.ofSubspace s.splitE.2.1) (F.ofSubspace s.splitF.2.1) := fun p => L p.1
  have hV' : IsOpen (Prod.fst ⁻¹' Vo : Set (G × s.K)) := hVo.preimage continuous_fst
  have hin : ∀ p : G × s.K, p ∈ Prod.fst ⁻¹' Vo ∩ Ct ×ˢ (univ : Set s.K) → p.1 ∈ Vo ∩ Ct := fun p hp => ⟨hp.1, hp.2.1⟩
  have hπ : ∀ Z : ScBanach, ∃ π : ScOperator (ScBanach.paramProd (G × s.K) Z) (ScBanach.paramProd G Z), ∀ m p, π m p = (p.1.1, p.2) := fun Z =>
    ⟨⟨fun m => ((ContinuousLinearMap.fst ℝ G s.K).comp (ContinuousLinearMap.fst ℝ (G × s.K) (Z m))).prod (ContinuousLinearMap.snd ℝ (G × s.K) (Z m)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have b1 : IsScSmooth (E := ScBanach.paramProd (G × s.K) (E.ofSubspace s.splitE.2.1)) (F := F.ofSubspace s.splitF.2.1) ((Prod.fst ⁻¹' Vo ∩ Ct ×ˢ (univ : Set s.K)) ×ˢ univ) (famMap L') := by
    obtain ⟨π, hπ⟩ := hπ (E.ofSubspace s.splitE.2.1)
    have hd := (isRelOpenInQuadrant_param hQ hV' (E.ofSubspace s.splitE.2.1)).isScDomain
    refine (IsScSmooth.comp hd (isRelOpenInQuadrant_param hCt hVo _).isScDomain a3 (π.isScSmooth hd) fun p hp => ?_).congr hd fun p _ => ?_
    · rw [hπ]; exact ⟨hin _ hp.1, mem_univ _⟩
    · rw [comp_apply, hπ]; rfl
  have b2 : IsScSmooth (E := ScBanach.paramProd (G × s.K) (F.ofSubspace s.splitF.2.1)) (F := E.ofSubspace s.splitE.2.1) ((Prod.fst ⁻¹' Vo ∩ Ct ×ˢ (univ : Set s.K)) ×ˢ univ) (famInv L') := by
    obtain ⟨π, hπ⟩ := hπ (F.ofSubspace s.splitF.2.1)
    have hd := (isRelOpenInQuadrant_param hQ hV' (F.ofSubspace s.splitF.2.1)).isScDomain
    refine (IsScSmooth.comp hd (isRelOpenInQuadrant_param hCt hVo _).isScDomain a4 (π.isScSmooth hd) fun p hp => ?_).congr hd fun p _ => ?_
    · rw [hπ]; exact ⟨hin _ hp.1, mem_univ _⟩
    · rw [comp_apply, hπ]; rfl
  -- the estimate
  have h3 : FamilyEstimate (Ct ×ˢ (univ : Set s.K)) (scIsoConjMap Θ T f) L' := fun m ε hε => by
    obtain ⟨r, hr, h1⟩ := hc m (ε / (‖(T m).toContinuousLinearMap‖ + 1)) (by positivity)
    obtain ⟨r₁, hr₁, h2⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨r₂, hr₂, h4⟩ := Metric.isOpen_iff.1 hVo 0 hVo0
    obtain ⟨O, hO, hUO⟩ := hU.relOpen
    have hO1 : ∀ᶠ p : G × E m in 𝓝 0, (ScBanach.paramProd G E).toBase m p ∈ O := ((ScBanach.paramProd G E).toBase m).continuous.continuousAt.eventually
      (hO.mem_nhds (by rw [map_zero]; exact (hUO ▸ h0U).1))
    have hsm : Tendsto (fun p : (G × s.K) × (E.ofSubspace s.splitE.2.1) m => (Θ m).symm p) (𝓝 0) (𝓝 0) := by
      have := (Θ m).symm.continuous.tendsto 0
      rwa [map_zero] at this
    have hx : ∀ᶠ p : (G × s.K) × (E.ofSubspace s.splitE.2.1) m in 𝓝 0, ‖((Θ m).symm p).2‖ < r := by
      have h5 := (continuous_snd.tendsto (0 : G × E m)).comp hsm
      exact h5.norm.eventually_lt_const (by rw [Prod.snd_zero, norm_zero]; exact hr)
    obtain ⟨ρ, hρ, h5⟩ := Metric.eventually_nhds_iff.1 ((hsm.eventually hO1).and hx)
    refine ⟨min ρ (min r₁ r₂), by positivity, fun p hp hpr w w' hw hw' => ?_⟩
    obtain ⟨b, k⟩ := p
    have q1 : ∀ w : (E.ofSubspace s.splitE.2.1) m, ‖w‖ < min ρ (min r₁ r₂) → (b, ScBanach.liftB hK m k + (show E.levelSub s.X m from w).1) ∈ (ScBanach.paramProd G E).lvlSet U m ∧
        ‖ScBanach.liftB hK m k + (show E.levelSub s.X m from w).1‖ < r := fun w hw => by
      have := h5 (y := (((b, k), w) : (G × s.K) × (E.ofSubspace s.splitE.2.1) m)) (by
        rw [dist_zero_right, Prod.norm_def]; exact max_lt (hpr.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _)))
      rw [hΘ, paramSplit_symm] at this
      refine ⟨?_, this.2⟩
      rw [ScBanach.mem_lvlSet, hUO]
      exact ⟨this.1, by rw [ScBanach.paramProd_toBase]; exact ⟨hp.1, mem_univ _⟩⟩
    have hb : ‖b‖ < min r₁ r₂ := (norm_fst_le (b, k)).trans_lt (hpr.trans_le (min_le_right _ _))
    have hbV : b ∈ Vo ∩ Ct := ⟨h4 (mem_ball_zero_iff.2 (hb.trans_le (min_le_right _ _))), hp.1⟩
    have q2 := h2 (y := (⟨b, hp.1⟩ : ↥Ct)) (by rw [Subtype.dist_eq, dist_zero_right]; exact hb.trans_le (min_le_left _ _)) _ _ (q1 w hw).2 (q1 w' hw').2
    have q3 : ∀ w, ‖w‖ < min ρ (min r₁ r₂) → levelMap (scIsoConjMap Θ T f) m (((b, k), w) : (G × s.K) × (E.ofSubspace s.splitE.2.1) m) =
        T m (levelMap (E := ScBanach.paramProd G E) (F := F) f m (b, ScBanach.liftB hK m k + (show E.levelSub s.X m from w).1)) := fun w hw => levelMap_scIsoConjMap Θ T hf (q1 w hw).1
    have q4 : L' (b, k) m (w - w') = (T m (S b m (show E.levelSub s.X m from w - w').1)).2 := by
      rw [hT, ← projOp_eq_splitScIso s.splitF hC]; exact a1 b hbV m _
    have q5 : ScBanach.liftB hK m k + (show E.levelSub s.X m from w).1 - (ScBanach.liftB hK m k + (show E.levelSub s.X m from w').1) = (show E.levelSub s.X m from w - w').1 := add_sub_add_left_eq_sub _ _ _
    rw [q5] at q2
    rw [q3 w hw, q3 w' hw', q4, ← Prod.snd_sub, ← map_sub, ← Prod.snd_sub, ← map_sub]
    refine (norm_snd_le _).trans (((T m).toContinuousLinearMap.le_opNorm _).trans ((mul_le_mul_of_nonneg_left q2 (norm_nonneg _)).trans ?_))
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (T m).toContinuousLinearMap]
  have key := isConjugateToBasicGerm_of_family hQ hU' h0' hg hV' (show (0 : G × s.K).1 ∈ Vo from hVo0) (fun m => (a2 m).imp fun c hc => ⟨hc.1, fun p hp => hc.2 p.1 (hin p hp)⟩) b1 b2 h3
  set V := (Θ 0) ⁻¹' ((Prod.fst ⁻¹' Vo : Set (G × s.K)) ×ˢ (univ : Set ((E.ofSubspace s.splitE.2.1) 0)))
  have hVV : IsOpen V := (hV'.prod isOpen_univ).preimage (Θ 0).continuous
  refine ⟨V, hVV, by rw [mem_preimage, map_zero]; exact ⟨hVo0, mem_univ _⟩, ?_⟩
  have himg : Θ 0 '' (U ∩ V) = (Θ 0).symm ⁻¹' U ∩ (Prod.fst ⁻¹' Vo : Set (G × s.K)) ×ˢ univ := by
    rw [ContinuousLinearEquiv.image_eq_preimage_symm, preimage_inter]
    congr 1
  refine IsConjugateToBasicGerm.of_scIso (hU.inter_isOpen hVV) Θ T (by rw [himg]; exact hU'.inter_isOpen (hV'.prod isOpen_univ)) ?_
  rw [himg]
  refine key.congr fun u _ => ?_
  simp only [shiftedGerm, scIsoConjMap, map_zero, map_sub]

/-- **The operators may be changed by operators which tend to `0` in the norm.** -/
theorem Contracts.congr_family {P V W : Type*} [TopologicalSpace P] {p₀ : P} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {f : P → V → W} {T T' : P → V →L[ℝ] W}
    (h : Contracts f T p₀) (hT : Tendsto (fun p => ‖T p - T' p‖) (𝓝 p₀) (𝓝 0)) : Contracts f T' p₀ := fun ε hε => by
  obtain ⟨r, hr, h1⟩ := h (ε / 2) (half_pos hε)
  refine ⟨r, hr, ?_⟩
  filter_upwards [h1, hT.eventually_lt_const (half_pos hε)] with p a1 a2 k k' hk hk'
  calc _ = ‖(f p k - f p k' - T p (k - k')) + (T p - T' p) (k - k')‖ := by congr 1; rw [_root_.sub_apply]; abel
    _ ≤ ε / 2 * ‖k - k'‖ + ε / 2 * ‖k - k'‖ := (norm_add_le _ _).trans (add_le_add (a1 k k' hk hk') (((T p - T' p).le_opNorm _).trans (mul_le_mul_of_nonneg_right a2.le (norm_nonneg _))))
    _ = _ := by ring

/-- **The conjugation to a basic germ for the families with constants.** Let `T_b` have parametrices at every parameter `b ∈ C̃` near `0` on every level, let `S_b(c, x) = T_b x + Z x + K_b c + R_b(c, x)` be a family as in
`IsConstFamily`, `c` in a space `K` of finite dimension, and let `f(b, c, x)` be sc-smooth with the estimate for the family `S` on every level. Then `S_0` is sc-Fredholm and `f - f(0)` is conjugate to a basic germ. -/
theorem IsConstFamily.isConjugateToBasicGerm {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (hCt : IsPartialQuadrant (ScBanach.const G) Ct) (h0 : (0 : G) ∈ Ct)
    {T : G → ScOperator E F} {O : Set G} (hO : IsOpen O) (hO0 : (0 : G) ∈ O) (H : HasParametrices (fun b : ↥Ct => T b) {b | b.1 ∈ O}) {S : G → ScOperator ((ScBanach.const K).prod E) F}
    (hS : IsConstFamily Ct T S) {U : Set ((ScBanach.paramProd G ((ScBanach.const K).prod E)) 0)} (hU : IsRelOpenInQuadrant (ScBanach.paramProd G ((ScBanach.const K).prod E)) (Ct ×ˢ univ) U)
    (h0U : (0 : (ScBanach.paramProd G ((ScBanach.const K).prod E)) 0) ∈ U) {f : (ScBanach.paramProd G ((ScBanach.const K).prod E)) 0 → F 0} (hf : IsScSmooth U f)
    (hc : ∀ m, Contracts (fun (b : ↥Ct) (x : ((ScBanach.const K).prod E) m) => levelMap (E := ScBanach.paramProd G ((ScBanach.const K).prod E)) (F := F) f m (b.1, x)) (fun b => S b m) ⟨0, h0⟩) :
    IsScFredholm (S 0) ∧ ∃ V : Set ((ScBanach.paramProd G ((ScBanach.const K).prod E)) 0), IsOpen V ∧ (0 : (ScBanach.paramProd G ((ScBanach.const K).prod E)) 0) ∈ V ∧
      IsConjugateToBasicGerm (U ∩ V) fun u => f u - f 0 := by
  have h1 := H.hasSmoothInverses hCt h0 hO hO0 hS
  exact ⟨h1.1, h1.isConjugateToBasicGerm hCt h0 hU h0U hf hc⟩

/-- **Example**: `f(b, x) = S_b x + a` with a smooth point `a`, for any sc-smooth family with `HasSmoothInverses`. -/
theorem HasSmoothInverses.isConjugateToBasicGerm_linear (hCt : IsPartialQuadrant (ScBanach.const G) Ct) (h0 : (0 : G) ∈ Ct) {S : G → ScOperator E F} (hS : HasSmoothInverses Ct S) {O : Set G} (hO : IsOpen O)
    (hO0 : (0 : G) ∈ O) (hs : IsScSmooth (E := ScBanach.paramProd G E) (F := F) ((O ∩ Ct) ×ˢ univ) fun p => S p.1 0 p.2) {a : F 0} (ha : a ∈ F.smooth) :
    ∃ V : Set ((ScBanach.paramProd G E) 0), IsOpen V ∧ (0 : (ScBanach.paramProd G E) 0) ∈ V ∧ IsConjugateToBasicGerm (((O ∩ Ct) ×ˢ univ) ∩ V) fun u => (S u.1 0 u.2 + a) - (S 0 0 0 + a) := by
  have hU := isRelOpenInQuadrant_param hCt hO E
  refine hS.isConjugateToBasicGerm hCt h0 hU ⟨⟨hO0, h0⟩, mem_univ _⟩ (f := fun u => S u.1 0 u.2 + a) (hs.add hU.isScDomain (isScSmooth_const_of_mem_smooth hU.isScDomain ha)) fun m ε hε => ?_
  obtain ⟨y, hy⟩ := F.mem_smooth_iff.1 ha m
  refine ⟨1, one_pos, Eventually.of_forall fun b k k' _ _ => ?_⟩
  have e : ∀ x : E m, levelMap (E := ScBanach.paramProd G E) (F := F) (fun u => S u.1 0 u.2 + a) m (b.1, x) = S b m x + y := fun x =>
    levelMap_eq_of_toBase_eq (by rw [map_add, hy, (S b).toBase_comm, ScBanach.paramProd_toBase])
  beta_reduce
  rw [e, e, map_sub, add_sub_add_right_eq_sub, sub_self, norm_zero]
  positivity

end Main

/-! ## 3. Strong bundle isomorphisms -/

/-- **Conjugation to a basic germ is invariant under strong bundle isomorphisms** `Φ : U ◁ F → U₁ ◁ F₁` with `φ(0) = 0`: if the section `k₁` of `U₁ ◁ F₁` is near `0` the push-forward of `k`, and `k₁` is conjugate to a
basic germ, then `k` is. In this way a parameter which rotates a half of a neck may be moved into the domain of the maps before the estimates are made. -/
theorem _root_.Polyfold.IsConjugateToBasicGerm.of_strongBundleIso {E F E₁ F₁ : ScBanach} {C : Set (E 0)} {C₁ : Set (E₁ 0)} {U : Set (E 0)} {U₁ : Set (E₁ 0)} (hU : IsRelOpenInQuadrant E C U)
    (hU₁ : IsRelOpenInQuadrant E₁ C₁ U₁) (h0U : (0 : E 0) ∈ U) {Φ : E 0 × F 0 → E₁ 0 × F₁ 0} {Φ' : E₁ 0 × F₁ 0 → E 0 × F 0} (hΦ : IsStrongBundleIso U U₁ Φ Φ') (h0 : IsStrongBundleMap.base Φ 0 = 0)
    {k : E 0 → F 0} {k₁ : E₁ 0 → F₁ 0} (hk : ∀ᶠ u in 𝓝 (0 : E 0), u ∈ U → (Φ (u, k u)).2 = k₁ (IsStrongBundleMap.base Φ u)) (h : IsConjugateToBasicGerm U₁ k₁) : IsConjugateToBasicGerm U k := by
  obtain ⟨Pn, Q, i1, i2, i3, i4, i5, i6, W, Ct, U'', Ψ, Ψ', G, hb, Bc, hCt, hU'', hΨ, h0Ψ, hG, hh, hev⟩ := h
  have hb1 : ∀ u ∈ U, IsStrongBundleMap.base Φ u ∈ U₁ := fun u hu => (hΦ.toFun.mapsTo (x := (u, 0)) ⟨hu, mem_univ _⟩).1
  have hcomp : ∀ u ∈ U, ∀ v, (Ψ (Φ (u, v))).1 = IsStrongBundleMap.base Ψ (IsStrongBundleMap.base Φ u) := fun u hu v => by
    have e : Φ (u, v) = (IsStrongBundleMap.base Φ u, (Φ (u, v)).2) := Prod.ext (hΦ.toFun.fst_independent u hu v 0) rfl
    rw [e]; exact hΨ.toFun.fst_independent _ (hb1 u hu) _ _
  refine ⟨Pn, Q, i1, i2, i3, i4, i5, i6, W, Ct, U'', _, _, G, hb, Bc, hCt, hU'', IsStrongBundleIso.trans hU hU₁ hU'' hΦ hΨ, ?_, hG, hh, ?_⟩
  · change (Ψ (Φ (0, 0))).1 = 0
    rw [hcomp 0 h0U, h0, h0Ψ]
  · have hcont : Tendsto (IsStrongBundleMap.base Φ) (𝓝[U] 0) (𝓝 0) := by
      have h1 : ContinuousOn Φ (U ×ˢ univ) := hΦ.toFun.isScSmooth_zero.isSc1.isSc0.continuousOn_base
      have h4 : ContinuousWithinAt (fun u : E 0 => ((u, 0) : E 0 × F 0)) U 0 := (continuous_id.prodMk continuous_const).continuousWithinAt
      have h5 : ContinuousWithinAt (fun u : E 0 => Φ (u, 0)) U 0 := ContinuousWithinAt.comp (t := U ×ˢ (univ : Set (F 0))) (h1 (0, 0) ⟨h0U, mem_univ _⟩) h4 fun u hu => ⟨hu, mem_univ _⟩
      have h2 : ContinuousWithinAt (IsStrongBundleMap.base Φ) U 0 := h5.fst
      have h3 := h2.tendsto
      rwa [h0] at h3
    filter_upwards [hk, eventually_nhdsWithin_iff.1 (hcont.eventually hev)] with u e1 e2 hu
    have e : Φ (u, k u) = (IsStrongBundleMap.base Φ u, k₁ (IsStrongBundleMap.base Φ u)) := Prod.ext (hΦ.toFun.fst_independent u hu _ _) (e1 hu)
    change (Ψ (Φ (u, k u))).2 = hb (Ψ (Φ (u, 0))).1
    rw [hcomp u hu, e]
    exact e2 hu (hb1 u hu)

end SFT.Fredholm
