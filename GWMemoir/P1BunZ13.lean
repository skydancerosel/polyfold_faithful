import GWMemoir.P1BunZ12

/-!
# The realisation of the fibres on the family: the charts `T_j` and the assembly

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8: the fibre of
`W` over a stable map and `∂̄_J`), §2.4 (Theorem 2.50, pp. 49–52), (4.18) (p. 116) and Theorem 1.12
(p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the family `P1GData2`.

* `p1bz13Zero`: over `a = 0` on any tree chart, the realisation along `M ∘ exp_c(η)`;
* **`p1bz13T`**: the realisation of the fibres of `T_j` by forms, at every point, for
  `rT j ≤ p1bwTRad`;
* **`p1bz13C0`**: the realisation at the points `(0, 0, η)` of `C_{s,j}`, the stable maps with two
  nodes;
* **`p1bz13Real`**: the realisation of all fibres of the family (`P1Bz8Real`) from one at the points
  of the corner charts with `(a₁, a₂) ≠ 0` (`P1Bz13Cor`); the complex structures `p1bz9J` represent
  `ξ ↦ ξ ∘ j` in it (`p1bz13Real_cx`);
* **`p1bz13_ordTrans`**: the bundle transitions with their complex linearity from this realisation
  and the two conditions `P1Bz7ChGeo`, `P1Bz8LocW`; `p1bz13_nil_witness`: the hypotheses hold
  together on the family with the smooth chart alone.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

open Neck (stdCutoff isCutoff_stdCutoff)

/-! ## 0. Change of the marked points -/

section Cast

variable {L : Type 1} {g₀ : L} {J : L → L}

/-- A realisation does not depend on the marked points kept. -/
def p1bz13Forget {m n : ℕ} {X : NodalSurface m} {u : X.S → S2} (P : P1Bz10At L g₀ J X u)
    (ι : Fin n ↪ Fin m) : P1Bz10At L g₀ J (X.forgetMarked ι) u :=
  ⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩

/-- A realisation does not depend on the marked points. -/
def p1bz13Set {m n : ℕ} {X : NodalSurface m} {u : X.S → S2} (P : P1Bz10At L g₀ J X u)
    (z : Fin n → X.S) (hz : Injective z) (hzn : ∀ i, ∀ p ∈ X.nodes, z i ∉ p) :
    P1Bz10At L g₀ J (X.setMarked z hz hzn) u :=
  ⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩

/-- A realisation on the nodal sphere of the tree `sphTree2` is one on `twoSpheres`. -/
def p1bz13Two {u : S2 ⊕ S2 → S2} (P : P1Bz10At L g₀ J sphTree2.X u) :
    P1Bz10At L g₀ J twoSpheres u :=
  ⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩

/-- Realisations along equal stable maps. -/
def p1bz13Eq {m : ℕ} {d : ℝ} {α β : StableMap omS2 m 3 d} (h : α = β)
    (P : P1Bz10At L g₀ J β.dom β.u) : P1Bz10At L g₀ J α.dom α.u := by
  subst h; exact P

/-- Realisations along equal maps. -/
def p1bz13Map {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} (h : u' = u)
    (P : P1Bz10At L g₀ J X u) : P1Bz10At L g₀ J X u' := by
  subst h; exact P

end Cast

/-! ## 1. Over `a = 0` on a tree chart -/

section Zero

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **The realisation over `a = 0`** along `N ∘ exp_c(η_y)`, for a fibre read in the forms of the
chart by `rd`, with the section `ntN C y`. -/
def p1bz13Zero (hcap : NTNodeDiscs c) {y : (ntEuSc C) 0} (H : NTZeroHypO C hcap y) (N : HolAutS2)
    {L : Type 1} {g₀ : L} {J : L → L} (rd : L → (ntFib C) 0) (hinj : Injective rd)
    (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v)) (hg : rd g₀ = ntN C hcap y) :
    P1Bz10At L g₀ J T.X (N.φ ∘ ntExp c C.L (ntKEta C y)) := by
  choose Ki hK hK' using fun z : T.X.S =>
    p1bz10_tr N C.L (c.fold z) (ntKEta C y z) (H.unit z)
  exact p1bz10Val (X := T.X) (u := N.φ ∘ ntExp c C.L (ntKEta C y))
    C.ntAtlas C.δ C.h0 C.hmono (fun v => (rd v).1)
    (fun v w h => hinj (Subtype.ext h)) (fun v => (rd v).2)
    (fun v => congrArg Subtype.val (hrJ v))
    (fun z => (N.d (C.L.ex ⟨c.fold z, ntKEta C y z⟩)).comp
      (C.L.transport jStd (c.fold z) (ntKEta C y z))) Ki hK hK'
    (fun z => p1bz10_tr_J N C.L (c.fold z) (ntKEta C y z))
    (F₀ := ntSecF c C.L (ntKEta C y)) (by rw [hg]; exact H.rep)
    (fun z => by
      rw [p1bz10_dbar_aut, ContinuousLinearMap.comp_assoc]
      congr 1
      change _ = C.L.transport jStd (c.fold z) (ntKEta C y z) *
        (Ring.inverse (C.L.transport jStd (c.fold z) (ntKEta C y z)) *
          T.X.dbar jStd (ntExp c C.L (ntKEta C y)) z)
      rw [← mul_assoc, Ring.mul_inverse_cancel _ (H.unit z), one_mul])

end Zero

/-! ## 2. The charts `T_j` -/

section T

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (TF : P1GBTFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- The complex structure of the fibre of `T_j` at `x`. -/
abbrev p1bz13JT (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O) :
    (p1bcTB TF In h322 j).rep.L x →L[ℝ] (p1bcTB TF In h322 j).rep.L x :=
  p1bz9JL (p1bcTFam D.CT) (p1bz9JC D.CT 0) (fun _ w => p1bz9_rho D.CT _ w) x.down.1.1

/-- The object of `T_j` at `x` with the stabilization points kept. -/
abbrev p1bz13ObT (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O) :=
  p1TripObj (p1tuLam (D.hΛT j) (p1t1In x.down)) (D.hRT j)
    (p1toPt D.CT D.hle isCutoff_stdCutoff (p1tuPt (p1t1In x.down)) (p1tuPt_lt _))

/-- The vectors of the fibre of `T_j` are the forms with `ρ_a w = w`. -/
lemma p1bz13T_fix (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O)
    (v : (p1bcTB TF In h322 j).rep.L x) :
    p1b3Rho D.CT (fun _ => x.down.1.1.2 p1nbJ) 0 v.1.down = v.1.down := by
  have hae : (fun _ => x.down.1.1.2 p1nbJ : Fin sphTree2.k → ℂ) = x.down.1.1.2 :=
    funext fun k => by rw [p1nb_fin_eq k]
  have h := (p1f_mem_LU (p1bcTFam D.CT)).1 v.2
  have hP : (p1bcTFam D.CT).P x.down.1.1 = p1b3Rho D.CT x.down.1.1.2 :=
    p1bcFam_P ℂ (p1b3Fam D.CT) (ntSpA1_pos D.CT) (p1bc_ntSpA1_lt_ntA0 D.CT) one_pos
      (p1bwT_mem In h322 j x).1.le
  rw [hP] at h
  rw [hae]
  exact h

lemma p1bz13T_g0 (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O) (ha0 : x.down.1.1.2 p1nbJ = 0) :
    (p1bcTg TF In h322 j x).1.down = ntN D.CT ntNodeDiscs_centre2 x.down.1.2 := by
  change ntFillG D.CT ntNodeDiscs_centre2 (fun _ => ntcE D.CT)
    (parPr ℂ (Fin sphTree2.k → ℂ) (ntEuSc D.CT) 0 x.down.1) = _
  rw [p1bwT_pr_zero In h322 j x ha0, ntFillG_zero]

/-- The realisation over `a = 0` on `twoSpheres`. -/
def p1bz13T0 (j : Fin nT) (hrT : D.rT j ≤ p1bwTRad TF) (x : (p1gbΨ D In h322 (.T j)).O)
    (ha0 : x.down.1.1.2 p1nbJ = 0) :
    P1Bz10At ((p1bcTB TF In h322 j).rep.L x) (p1bcTg TF In h322 j x) (p1bz13JT TF In h322 j x)
      sphTree2.X ((p1MobAut (D.cT j)).φ ∘ ntExp ntCentre2 D.CT.L (ntKEta D.CT x.down.1.2)) :=
  p1bz13Zero D.CT ntNodeDiscs_centre2
    (p1bzRad_spec D.CT TF.hL p1bwT_hs0 ((p1bwT_mem In h322 j x).2.2.trans_le hrT)).1
    (p1MobAut (D.cT j)) (fun v => v.1.down) (fun v w h => Subtype.ext (ULift.ext _ _ h))
    (fun v => rfl) (p1bz13T_g0 TF In h322 j x ha0)

/-- **The realisation at the points of `T_j` with a node.** -/
def p1bz13T0' (j : Fin nT) (hrT : D.rT j ≤ p1bwTRad TF) (x : (p1gbΨ D In h322 (.T j)).O)
    (ha0 : x.down.1.1.2 p1nbJ = 0) :
    P1Bz10At ((p1bcTB TF In h322 j).rep.L x) (p1bcTg TF In h322 j x) (p1bz13JT TF In h322 j x)
      (p1bz13ObT In h322 j x).dom (p1bz13ObT In h322 j x).u :=
  p1bz13Eq (p1TripObj_of_zero _ _ _ ha0)
    (p1bz13Set (X := twoSpheres) (p1bz13Map (X := twoSpheres)
      (p1bw_map0 D.CT D.hle TF.hL (D.cT j) x.down.1.2) (p1bz13Two (p1bz13T0 TF In h322 j hrT x ha0))) _ _ _)

lemma p1bz13T_u (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O)
    (ha : x.down.1.1.2 p1nbJ ∈ t4kΛ) :
    p1NMapSa p1NLoc (D.cT j) stdCutoff (x.down.1.1.2 p1nbJ) (p1NEta (p1nb_isStdNeck D.CT) D.CT.δ
        D.CT.h0 D.CT.hmono (p1nb_dense D.CT) (p1nbIncl D.CT D.hle x.down.1.2)) =
      p1bz12U (x.down.1.1.2 p1nbJ) (ntKEta D.CT x.down.1.2) (p1MobAut (D.cT j)) := by
  rw [p1bw_kEta]
  funext y
  change _ = p1Mob (D.cT j) (p1NGl stdCutoff (x.down.1.1.2 p1nbJ) (p1NPre p1NLoc _)
    ((t4kM (x.down.1.1.2 p1nbJ)).symm y))
  rw [t4kM_symm_eq ha]
  rfl

/-- The realisation over `a ≠ 0` on `S²`. -/
def p1bz13Te (j : Fin nT) (hrT : D.rT j ≤ p1bwTRad TF) (x : (p1gbΨ D In h322 (.T j)).O)
    (ha0 : x.down.1.1.2 p1nbJ ≠ 0) :
    P1Bz10At ((p1bcTB TF In h322 j).rep.L x) (p1bcTg TF In h322 j x) (p1bz13JT TF In h322 j x)
      sphere3 (p1bz12U (x.down.1.1.2 p1nbJ) (ntKEta D.CT x.down.1.2) (p1MobAut (D.cT j))) :=
  have hm := p1bwT_mem In h322 j x
  have H := (p1bzRad_spec D.CT TF.hL p1bwT_hs0 (hm.2.2.trans_le hrT)).1
  have ha : x.down.1.1.2 p1nbJ ∈ t4kΛ := ⟨ha0, p1bwT_half In h322 j x⟩
  have hlen : 8 < glLength (x.down.1.1.2 p1nbJ) :=
    p1bv_len (p := parPr ℂ (Fin sphTree2.k → ℂ) (ntEuSc D.CT) 0 x.down.1) hm.1 ha0
  p1bz12Glu D.CT ha (ntKEta D.CT x.down.1.2) (p1MobAut (D.cT j)) p1bwT_hs0
    ((norm_le_pi_norm _ p1nbJ).trans_lt hm.1)
    (fun v => v.1.down) (fun v w h => Subtype.ext (ULift.ext _ _ h))
    (p1bz13T_fix TF In h322 j x) (fun v => rfl)
    (fun z => p1bz5_gl_mdifferentiableAt isCutoff_stdCutoff
      (p1bv_reg D.CT ntNodeDiscs_centre2 TF.hL H).regD (by linarith) z)
    (p1bvF_isFormRep TF.hL p1bwT_hs0 (p1bcT_capBall TF) (p1bwT_pp TF In h322 j x) hm.1 hm.2.1 H ha)

/-- **The realisation at the points of `T_j` without a node.** -/
def p1bz13Te' (j : Fin nT) (hrT : D.rT j ≤ p1bwTRad TF) (x : (p1gbΨ D In h322 (.T j)).O)
    (ha0 : x.down.1.1.2 p1nbJ ≠ 0) :
    P1Bz10At ((p1bcTB TF In h322 j).rep.L x) (p1bcTg TF In h322 j x) (p1bz13JT TF In h322 j x)
      (p1bz13ObT In h322 j x).dom (p1bz13ObT In h322 j x).u :=
  p1bz13Eq (p1TripObj_of_ne _ _ _ ha0)
    (p1bz13Set (X := sphere3) (p1bz13Map (X := sphere3)
      (p1bz13T_u In h322 j x ⟨ha0, p1bwT_half In h322 j x⟩) (p1bz13Te TF In h322 j hrT x ha0)) _
        (nodeSaMarkM_injective ha0 (p1bwT_half In h322 j x) (p1TripMarked_adm_lam
          (p1tuLam (D.hΛT j) (p1t1In x.down))).inj) (fun _ _ hp => absurd hp (notMem_empty _)))

open scoped Classical in
/-- **The realisation of the fibres of `T_j` by forms**, at every point, for
`rT j ≤ p1bwTRad`. -/
def p1bz13T (j : Fin nT) (hrT : D.rT j ≤ p1bwTRad TF) (x : (p1gbΨ D In h322 (.T j)).O) :
    P1Bz10At ((p1bcTB TF In h322 j).rep.L x) (p1bcTg TF In h322 j x) (p1bz13JT TF In h322 j x)
      (p1bz7Ob D (.T j) x).dom (p1bz7Ob D (.T j) x).u :=
  p1bz13Forget (if ha0 : x.down.1.1.2 p1nbJ = 0 then p1bz13T0' TF In h322 j hrT x ha0
    else p1bz13Te' TF In h322 j hrT x ha0) p1TripLab

end T

/-! ## 3. The corner charts over `(a₁, a₂) = 0` -/

section C

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- The complex structure of the fibre of `C_{s,j}` at `x`. -/
abbrev p1bz13JC (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O) :
    (p1bcCB CF In h322 s j).rep.L x →L[ℝ] (p1bcCB CF In h322 s j).rep.L x :=
  p1bz9JL (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)) (p1bz9JC D.CC 0)
    (fun _ w => p1bz9_rho D.CC _ w) x.down.1.1

lemma p1bz13C_g0 (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O)
    (h0 : x.down.1.1 = 0) :
    (p1bcCg CF In h322 s j x).1.down = ntN D.CC ntNodeDiscs_centre3 x.down.1.2 := by
  change ntFillG D.CC ntNodeDiscs_centre3 (fun _ => ntcE D.CC) (p1bcCL D.CC 0 x.down.1) = _
  rw [p1bwC_L_zero In h322 s j x h0, ntFillG_zero]

/-- The realisation over `(a₁, a₂) = 0` on `chain3`. -/
def p1bz13C00 (s : Fin 3) (j : Fin nC) (hrC : D.rC s j ≤ p1bwCRad D)
    (x : (p1gbΨ D In h322 (.C s j)).O) (h0 : x.down.1.1 = 0) :
    P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x) (p1bz13JC CF In h322 s j x)
      chain3.X ((p1MobAut (D.κC s j)).φ ∘ ntExp ntCentre3 D.CC.L (ntKEta D.CC x.down.1.2)) :=
  p1bz13Zero D.CC ntNodeDiscs_centre3
    (p1bwRad_spec D.CC ntNodeDiscs_centre3 p1bcC_capBall
      ((p1bwC_norm_lt In h322 s j x).trans_le hrC)).1
    (p1MobAut (D.κC s j)) (fun v => v.1.down) (fun v w h => Subtype.ext (ULift.ext _ _ h))
    (fun v => rfl) (p1bz13C_g0 CF In h322 s j x h0)

/-- The object of `C_{s,j}` at `x` with the stabilization points kept. -/
abbrev p1bz13ObC (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O) :=
  p1CObj (D.hRC s j) isCutoff_stdCutoff (p1cuPt x.down)

/-- **The realisation at the points of `C_{s,j}` with two nodes.** -/
def p1bz13C0 (s : Fin 3) (j : Fin nC) (hrC : D.rC s j ≤ p1bwCRad D)
    (x : (p1gbΨ D In h322 (.C s j)).O) (h0 : x.down.1.1 = 0) :
    P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x) (p1bz13JC CF In h322 s j x)
      (p1bz7Ob D (.C s j) x).dom (p1bz7Ob D (.C s j) x).u :=
  let P : P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x)
      (p1bz13JC CF In h322 s j x) (p1bz13ObC In h322 s j x).dom (p1bz13ObC In h322 s j x).u :=
    p1bz13Eq (p1CObj_of_00 _ _ _ (congrArg Prod.fst h0) (congrArg Prod.snd h0))
      (p1bz13Forget (n := 5) (p1bz13C00 CF In h322 s j hrC x h0) (Function.Embedding.refl _))
  ⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩

end C

/-! ## 4. The assembly on the covering family -/

section All

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

/-- **The realisation at the points of the corner charts with a gluing parameter `≠ 0`**: the
stable maps with at most one node near those with two. -/
def P1Bz13Cor : Type 1 := ∀ s j (x : (p1gbΨ D In h322 (.C s j)).O), x.down.1.1 ≠ 0 →
  P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x) (p1bz13JC CF In h322 s j x)
    (p1bz7Ob D (.C s j) x).dom (p1bz7Ob D (.C s j) x).u

set_option hygiene false in
local notation "NW" => p1bw13Nodal CF In h322 hrN hrT hrC
set_option hygiene false in
local notation "JW" => p1bz9J (p1bz6_zeros In h322 hrN) (p1bwT_zeros In h322 hrT)
  (p1bw13_zeros CF In h322 hrC)
set_option hygiene false in
local notation "CW" => p1bt5Charts (TF := TF) (CF := CF) (hzN := p1bz6_zeros In h322 hrN)
  (hzT := p1bwT_zeros In h322 hrT) (hzC := p1bw13_zeros CF In h322 hrC) H

variable (K : P1Bz13Cor CF In h322)

open scoped Classical in
/-- **The realisation of all fibres**, from the one at the points of the corner charts with a
gluing parameter `≠ 0`. -/
def p1bz13At : ∀ i (x : (p1gbΨ D In h322 i).O),
    P1Bz10At ((p1gbAllB (NW) i).rep.L x) (p1gbAllG (NW) i x) (JW i x)
      (p1bz7Ob D i x).dom (p1bz7Ob D i x).u
  | .sm, x => p1bz10Sm D In h322 x
  | .N s j, x => p1bz12N NF In h322 s j (hrN s j) x
  | .T j, x => p1bz13T TF In h322 j (hrT j) x
  | .C s j, x => if h0 : x.down.1.1 = 0 then
      p1bz13C0 CF In h322 s j ((hrC s j).trans (p1bw12Rad_le_C D)) x h0
    else K s j x h0

/-- **The realisation `P1Bz8Real` of the covering family.** -/
def p1bz13Real : P1Bz8Real CF In h322 hrN hrT hrC :=
  p1bz10Real (p1bz13At CF In h322 hrN hrT hrC K)

/-- **The complex structures `J_i(x)` represent `ξ ↦ ξ ∘ j`** in `p1bz13Real`. -/
theorem p1bz13Real_cx : ∀ i x v ξ, (p1bz13Real CF In h322 hrN hrT hrC K).Rep i x v ξ →
    (p1bz13Real CF In h322 hrN hrT hrC K).Rep i x (JW i x v)
      fun p => (ξ p).comp ((p1bz7Ob D i x).dom.j.J p) :=
  p1bz10Real_cx (p1bz13At CF In h322 hrN hrT hrC K)

variable (H : P1Bt5Data NF In h322)
  (HG : P1Bz7ChGeo (p1bz13Real CF In h322 hrN hrT hrC K) (p1bt3Φ (CW)) (p1bt3Φi (CW)))
  (HL : P1Bz8LocW CF In h322 hrN hrT hrC (p1bz13Real CF In h322 hrN hrT hrC K))

include HG in
/-- **The explicit cocycle with its complex linearity** for the complex structures `p1bz9J`: the
fibre charts over the overlaps with `Ψ_sm` are the pull-back of forms (`HG`), and the pull-back of
forms is locally given by ambient sc-smooth maps between the nodal charts (`HL`). -/
theorem p1bz13_ordTrans :
    P1ordTrans D In h322 (p1gbAllB (NW)) (p1gbAllG (NW)) (p1bz8Cocycle CF In h322 hrN hrT hrC H HL)
      ∧ P1Bu1CxFor (JW) (p1bz8Cocycle CF In h322 hrN hrT hrC H HL) :=
  ⟨p1bz8_ordTrans_w13 CF In h322 hrN hrT hrC H HG HL,
    p1bz8_cxFor_w13 CF In h322 hrN hrT hrC H HG HL (p1bz9J_sq _ _ _)
      (p1bz13Real_cx CF In h322 hrN hrT hrC K)⟩

end All

section Nil

variable {D : P1GData2 0 0 0} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

/-- **The hypotheses of `p1bz13_ordTrans` hold together** on the family with the smooth chart
alone. -/
theorem p1bz13_nil_witness (H : P1Bt5Data NF In h322) : ∃ K : P1Bz13Cor CF In h322,
    P1Bz7ChGeo (p1bz13Real CF In h322 hrN hrT hrC K)
      (p1bt3Φ (p1bt5Charts (TF := TF) (CF := CF) (hzN := p1bz6_zeros In h322 hrN)
        (hzT := p1bwT_zeros In h322 hrT) (hzC := p1bw13_zeros CF In h322 hrC) H))
      (p1bt3Φi (p1bt5Charts (TF := TF) (CF := CF) (hzN := p1bz6_zeros In h322 hrN)
        (hzT := p1bwT_zeros In h322 hrT) (hzC := p1bw13_zeros CF In h322 hrC) H)) ∧
    P1Bz8LocW CF In h322 hrN hrT hrC (p1bz13Real CF In h322 hrN hrT hrC K) := by
  refine ⟨fun _ j => j.elim0, ⟨?_, ?_⟩, ⟨fun _ j => j.elim0, fun _ j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, fun _ j => j.elim0⟩⟩
  · rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x z h
    · obtain rfl := mb_eq_of_rel (p1gb_hG D In h322 .sm) h
      exact P1Bz7Real.geo_refl .sm x
    all_goals exact j.elim0
  · rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x z h
    · obtain rfl := mb_eq_of_rel (p1gb_hG D In h322 .sm) h
      exact P1Bz7Real.geo_refl .sm x
    all_goals exact j.elim0

end Nil

end GWMemoir
