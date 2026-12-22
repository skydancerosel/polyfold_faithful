import GWMemoir.P1BunU15
import GWMemoir.P1BunWa12

/-!
# The pull-back of represented forms between two corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §3.1 (pp. 63–70), (4.18) (p. 116) and Theorem 1.12 (p. 9), for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.  For two points of `C_{s,j}`, `C_{s,j'}` with related maps, a map of the fibres
which carries the vector of a form `F` to the vector `ρ_{a'} V'`, `V'` the vector of a form `F'`
with the conditions `P1bucCond`, is the pull-back of forms along the isomorphism of the stable maps.

* `p1buc16_abs`: the statement for abstract realisations;
* **`p1buc16_geo`**: the statement for the realisations of the corner charts, for all four types.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Realisations along equal maps -/

section Cast

variable {L : Type 1} {g₀ : L} {J : L → L}

/-- `p1bz13Map` does not change the represented forms. -/
lemma p1buc16_map_rep {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} (h : u' = u)
    (P : P1Bz10At L g₀ J X u) (v : L) (ζ : Form E2 X) : (p1bz13Map h P).Rep v ζ ↔ P.Rep v ζ := by
  subst h; exact Iff.rfl

/-- Equal stable maps have equal forgetful maps. -/
lemma p1buc16_forget {d : ℝ} {lab : Fin 3 ↪ Fin 5} {α α₀ : StableMap omS2 5 3 d} (hα : α = α₀)
    (hs : ∀ x, (α.dom.forgetMarked lab).IsUnstableComponent x → 0 < α.dom.area omS2 α.u x)
    (hs₀ : ∀ x, (α₀.dom.forgetMarked lab).IsUnstableComponent x → 0 < α₀.dom.area omS2 α₀.u x) :
    α.forgetMarked lab hs = α₀.forgetMarked lab hs₀ := by
  subst hα; rfl

end Cast

section C

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

local notation "repC" => IsFormRep (A := D.CC.ntAtlas) (δ := D.CC.δ) (h0 := D.CC.h0)
  (hmono := D.CC.hmono)

/-! ## 2. The abstract statement -/

section Abs

variable {CF In h322} {s : Fin 3} {j j' : Fin nC} {x : (p1gbΨ D In h322 (.C s j)).O}
  {x' : (p1gbΨ D In h322 (.C s j')).O}

/-- **The pull-back of a represented form**, for realisations with the two directions of
`GWMemoir.P1BunU14` and an isomorphism with the pull-back of the glued forms. -/
theorem p1buc16_abs {α₀ α₀' : StableMap omS2 5 3 (D.CC.δ 0)} (hα : p1bz13ObC In h322 s j x = α₀)
    (hα' : p1bz13ObC In h322 s j' x' = α₀') {G : α₀.dom.S → S2} {G' : α₀'.dom.S → S2}
    (hU : α₀.u = (p1MobAut (D.κC s j)).φ ∘ G) (hU' : α₀'.u = (p1MobAut (D.κC s j')).φ ∘ G')
    (P : P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x)
      (p1bz13JC CF In h322 s j x) α₀.dom ((p1MobAut (D.κC s j)).φ ∘ G))
    (P' : P1Bz10At ((p1bcCB CF In h322 s j').rep.L x') (p1bcCg CF In h322 s j' x')
      (p1bz13JC CF In h322 s j' x') α₀'.dom ((p1MobAut (D.κC s j')).φ ∘ G'))
    (hs₀ : ∀ y, (α₀.dom.forgetMarked (p1cdLab (p1cdTau s))).IsUnstableComponent y →
      0 < α₀.dom.area omS2 α₀.u y)
    (hs₀' : ∀ y, (α₀'.dom.forgetMarked (p1cdLab (p1cdTau s))).IsUnstableComponent y →
      0 < α₀'.dom.area omS2 α₀'.u y)
    {h : Form E2 chain3.X → Form E2 α₀.dom} {h' : Form E2 chain3.X → Form E2 α₀'.dom}
    (hO : p1bucRO P h) (hI : p1bucRI P' h')
    (k : (α₀'.forgetMarked (p1cdLab (p1cdTau s)) hs₀').Iso
      (α₀.forgetMarked (p1cdLab (p1cdTau s)) hs₀))
    {v : (p1bcCB CF In h322 s j).rep.L x} {t : (p1bcCB CF In h322 s j').rep.L x'}
    (hk : ∀ F : Form E2 chain3.X, IsAntiOff jStd chain3.X ntCentre3.fold F →
      repC F (v.1.down : (ntFib D.CC) 0).1 → ∃ (F' : Form E2 chain3.X) (V' : (ntFib D.CC) 0),
        repC F' V'.1 ∧
        (t.1.down : (ntFib D.CC) 0) = p1b3Rho D.CC (p1bcCL D.CC 0 x'.down.1).1 0 V' ∧
        k.φ.pullbackForm (p1bucM (D.κC s j) G (h (p1bucL (ntKEta D.CC x.down.1.2) F))) =
          p1bucM (D.κC s j') G' (h' (p1bucL (ntKEta D.CC x'.down.1.2) F')))
    {ζ : Form E2 (p1bz7Ob D (.C s j) x).dom}
    (hv : (p1bz13Eq hα (p1bz13Map hU P)).Rep v ζ)
    (g : (p1bz7Ob D (.C s j) x).Iso (p1bz7Ob D (.C s j') x')) :
    (p1bz13Eq hα' (p1bz13Map hU' P')).Rep t (g.symm.φ.pullbackForm ζ) := by
  refine p1bvEq_into hα' hU' P' (p1CObj_forget _ _ _ _) hs₀' (fun f₀ => ?_) g
  obtain ⟨f₁, ζ₀, h1, h2⟩ := p1bvEq_out hα hU P (p1CObj_forget _ _ _ _) hs₀ hv f₀
  obtain ⟨a1, F, hF, hr, rfl⟩ := hO v ζ₀ h1
  obtain ⟨F', V', hr', ht, e⟩ := hk F hF hr
  have hf : f₁ = k.symm := p1by_iso_unique (In := In) (h322 := h322) (i := .C s j) (x := x)
    (p1buc16_forget hα (p1CObj_forget _ _ _ _) hs₀) f₁ k.symm
  have e1 : f₁.symm.φ.pullbackForm
      (p1bucM (D.κC s j) G (h (p1bucL (ntKEta D.CC x.down.1.2) F))) =
      p1bucM (D.κC s j') G' (h' (p1bucL (ntKEta D.CC x'.down.1.2) F')) := by
    rw [← e, hf]; rfl
  refine (congrArg (P'.Rep t) (h2.trans e1)).mpr (hI t V' F' ht hr' fun y => ?_)
  rw [← e]
  have hy : p1Mob (D.κC s j) (G (k.φ.φ y)) = p1Mob (D.κC s j') (G' y) :=
    (congrFun hU (k.φ.φ y)).symm.trans ((k.comm y).trans (congrFun hU' y))
  have h3 := a1 (k.φ.φ y)
  rw [hy] at h3
  exact NodalSurface.Iso.pullbackForm_mem jStd k.φ h3

end Abs

/-! ## 3. The realisations of the four types -/

section Types

variable {s : Fin 3} {j : Fin nC} (x : (p1gbΨ D In h322 (.C s j)).O)

lemma p1buc16_ob00 (h1 : x.down.1.1.1 = 0) (h2 : x.down.1.1.2 = 0) :
    p1bz13ObC In h322 s j x = p1bucOb00 (x := x) := p1CObj_of_00 _ _ _ h1 h2

lemma p1buc16_ob10 (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 = 0) :
    p1bz13ObC In h322 s j x = p1bucOb10 (x := x) h1 := p1CObj_of_10 _ _ _ h1 h2

lemma p1buc16_u00 : (p1bucOb00 (x := x)).u =
    (p1MobAut (D.κC s j)).φ ∘ p1byU (ntKEta D.CC x.down.1.2) :=
  congrArg (fun L => p1Mob (D.κC s j) ∘ ntExp ntCentre3 L (ntKEta D.CC x.down.1.2)) D.hL

lemma p1buc16_u10 (h1 : x.down.1.1.1 ≠ 0) : (p1bucOb10 (x := x) h1).u =
    (p1MobAut (D.κC s j)).φ ∘ p1cgGl10 (p1byU (ntKEta D.CC x.down.1.2)) stdCutoff x.down.1.1.1 :=
  congrArg (fun L => p1CMap10 L (D.κC s j) stdCutoff x.down.1.1.1 (ntKEta D.CC x.down.1.2)) D.hL

/-- The realisation over `(0, 0)` on the object `p1bucOb00`. -/
def p1bucCP00 (h0 : x.down.1.1 = 0) :
    P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x) (p1bz13JC CF In h322 s j x)
      (p1bucOb00 (x := x)).dom ((p1MobAut (D.κC s j)).φ ∘ p1byU (ntKEta D.CC x.down.1.2)) :=
  let P := p1bz13Map (congrArg (fun L => (p1MobAut (D.κC s j)).φ ∘
      ntExp ntCentre3 L (ntKEta D.CC x.down.1.2)) D.hL.symm)
    (p1bz13C00 CF In h322 s j ((hrC s j).trans (p1bw12Rad_le_C D)) x h0)
  ⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩

theorem p1buc16_00 (h0 : x.down.1.1 = 0) :
    p1bucRO (p1bucCP00 CF In h322 hrC x h0) (fun Φ => Φ) ∧
    p1bucRI (p1bucCP00 CF In h322 hrC x h0) (fun Φ => Φ) := by
  have key : ∀ (G G' : chain3.X.S → S2) (e : G' = G)
      (P : P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x)
        (p1bz13JC CF In h322 s j x) chain3.X ((p1MobAut (D.κC s j)).φ ∘ G)),
      (p1bucRO P (fun Φ => Φ) ∧ p1bucRI P (fun Φ => Φ)) →
      p1bucRO (G := G') (p1bz13Map (congrArg (fun G => (p1MobAut (D.κC s j)).φ ∘ G) e) P)
        (fun Φ => Φ) ∧
      p1bucRI (G := G') (p1bz13Map (congrArg (fun G => (p1MobAut (D.κC s j)).φ ∘ G) e) P)
        (fun Φ => Φ) := by
    rintro G _ rfl P h; exact h
  exact key _ (p1byU (ntKEta D.CC x.down.1.2)) (congrArg (fun L => ntExp ntCentre3 L
    (ntKEta D.CC x.down.1.2)) D.hL.symm) _
    (p1buc14_00 CF In h322 x ((hrC s j).trans (p1bw12Rad_le_C D)) h0)

variable {NF : P1GBNFit D} {TF : P1GBTFit D} (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF)
  (hrT : ∀ j, D.rT j ≤ p1bwTRad TF) {x}
  {v : (p1bcCB CF In h322 s j).rep.L x} {ζ : Form E2 (p1bz7Ob D (.C s j) x).dom}

set_option hygiene false in
local notation "RC" => p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)

lemma p1buc16_rep10 (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 = 0) :
    (RC (.C s j) x).Rep v ζ ↔ (p1bz13Eq (p1buc16_ob10 In h322 x h1 h2)
      (p1bz13Map (p1buc16_u10 In h322 x h1) (p1bucCP10 CF In h322 hrC x h1 h2))).Rep v ζ := by
  have h0 : ¬ x.down.1.1 = 0 := fun h => h1 (congrArg Prod.fst h)
  have e1 : RC (.C s j) x = p1byCor CF In h322 hrC s j x h0 := dif_neg h0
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
  exact Iff.rfl

lemma p1buc16_rep00 (h1 : x.down.1.1.1 = 0) (h2 : x.down.1.1.2 = 0) (h0 : x.down.1.1 = 0) :
    (RC (.C s j) x).Rep v ζ ↔ (p1bz13Eq (p1buc16_ob00 In h322 x h1 h2)
      (p1bz13Map (p1buc16_u00 In h322 x) (p1bucCP00 CF In h322 hrC x h0))).Rep v ζ := by
  have e1 : RC (.C s j) x = p1bz13C0 CF In h322 s j ((hrC s j).trans (p1bw12Rad_le_C D)) x h0 :=
    dif_pos h0
  rw [e1]
  have key : ∀ (α α₀ : StableMap omS2 5 3 (D.CC.δ 0)) (hα : α = α₀) (G : α₀.dom.S → S2)
      (hU : α₀.u = G)
      (P : P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x)
        (p1bz13JC CF In h322 s j x) α₀.dom α₀.u)
      (P' : P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x)
        (p1bz13JC CF In h322 s j x) α₀.dom G) (_ : ∀ v ζ, P.Rep v ζ ↔ P'.Rep v ζ)
      (v) (ζ : Form E2 α.dom),
      (p1bz13Eq hα P).Rep v ζ ↔ (p1bz13Eq hα (p1bz13Map hU P')).Rep v ζ := by
    rintro _ _ rfl _ rfl P P' h v ζ; exact h v ζ
  exact key _ _ (p1buc16_ob00 In h322 x h1 h2) _ (p1buc16_u00 In h322 x)
    (p1bz13Forget (n := 5) (p1bz13C00 CF In h322 s j ((hrC s j).trans (p1bw12Rad_le_C D)) x h0)
      (Function.Embedding.refl _)) (p1bucCP00 CF In h322 hrC x h0)
    (fun v ζ => (p1buc16_map_rep _ (p1bz13C00 CF In h322 s j
      ((hrC s j).trans (p1bw12Rad_le_C D)) x h0) v ζ).symm) v ζ

end Types

/-! ## 4. The pull-back between two corner charts -/

section Geo

variable {NF : P1GBNFit D} {TF : P1GBTFit D} (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF)
  (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)

set_option hygiene false in
local notation "RC" => p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)

/-- The case `a₁ = a₂ = 0`. -/
theorem p1buc16_geo00 {s : Fin 3} {j j' : Fin nC} {x : (p1gbΨ D In h322 (.C s j)).O}
    {x' : (p1gbΨ D In h322 (.C s j')).O} {eA eB eC eE : p1Conf3}
    (H : P1bucTr (D.κC s j) (D.κC s j') eA eB eC eE x.down.1.1 x'.down.1.1
      (ntKEta D.CC x.down.1.2) (ntKEta D.CC x'.down.1.2))
    (h₁ : x.down.1.1.1 = 0) (h₂ : x.down.1.1.2 = 0)
    (h₁' : x'.down.1.1.1 = 0) (h₂' : x'.down.1.1.2 = 0)
    {v : (p1bcCB CF In h322 s j).rep.L x} {t : (p1bcCB CF In h322 s j').rep.L x'}
    (hk : ∀ F : Form E2 chain3.X, IsAntiOff jStd chain3.X ntCentre3.fold F →
      repC F (v.1.down : (ntFib D.CC) 0).1 → ∃ (F' : Form E2 chain3.X) (V' : (ntFib D.CC) 0),
        repC F' V'.1 ∧
        (t.1.down : (ntFib D.CC) 0) = p1b3Rho D.CC (p1bcCL D.CC 0 x'.down.1).1 0 V' ∧
        P1bucCond (p1bxTg (D.κC s j) (D.κC s j')) (p1bxMd eA) (p1bxMd eB) (p1bxMd eC) (p1bxMd eE)
          x.down.1.1 x'.down.1.1 (p1byU (ntKEta D.CC x.down.1.2)) (p1byU (ntKEta D.CC x'.down.1.2))
          (p1bucL (ntKEta D.CC x.down.1.2) F) (p1bucL (ntKEta D.CC x'.down.1.2) F'))
    {ζ : Form E2 (p1bz7Ob D (.C s j) x).dom} (hv : (RC (.C s j) x).Rep v ζ)
    (g : (p1bz7Ob D (.C s j) x).Iso (p1bz7Ob D (.C s j') x')) :
    (RC (.C s j') x').Rep t (g.symm.φ.pullbackForm ζ) := by
  obtain ⟨k, hkf⟩ := p1buc15_iso00 H (p1cdTau s) h₁ h₂ (d := D.CC.δ 0)
    (p1buc16_u00 In h322 x) (p1buc16_u00 In h322 x')
    (hr := ((D.hRC s j).obj _ (p1co_lt (p1cuPt x.down))).1)
    (har := ((D.hRC s j).obj _ (p1co_lt (p1cuPt x.down))).2)
    (hr' := ((D.hRC s j').obj _ (p1co_lt (p1cuPt x'.down))).1)
    (har' := ((D.hRC s j').obj _ (p1co_lt (p1cuPt x'.down))).2)
    (p1CObj00_forget (p1cdTau s) _ _ _ _) (p1CObj00_forget (p1cdTau s) _ _ _ _)
  rw [p1buc16_rep00 CF In h322 hrC hrN hrT h₁ h₂ (Prod.ext h₁ h₂)] at hv
  rw [p1buc16_rep00 CF In h322 hrC hrN hrT h₁' h₂' (Prod.ext h₁' h₂')]
  have hk' : ∀ F : Form E2 chain3.X, IsAntiOff jStd chain3.X ntCentre3.fold F →
      repC F (v.1.down : (ntFib D.CC) 0).1 → ∃ (F' : Form E2 chain3.X) (V' : (ntFib D.CC) 0),
        repC F' V'.1 ∧
        (t.1.down : (ntFib D.CC) 0) = p1b3Rho D.CC (p1bcCL D.CC 0 x'.down.1).1 0 V' ∧
        k.φ.pullbackForm (p1bucM (D.κC s j) (p1byU (ntKEta D.CC x.down.1.2))
          (p1bucL (ntKEta D.CC x.down.1.2) F)) =
          p1bucM (D.κC s j') (p1byU (ntKEta D.CC x'.down.1.2))
          (p1bucL (ntKEta D.CC x'.down.1.2) F') := fun F hF hr => by
    obtain ⟨F', V', a1, a2, a3⟩ := hk F hF hr
    exact ⟨F', V', a1, a2, hkf _ _ a3⟩
  exact p1buc16_abs (h := fun Φ => Φ) (h' := fun Φ => Φ)
    (p1buc16_ob00 In h322 x h₁ h₂)
    (p1buc16_ob00 In h322 x' h₁' h₂') (p1buc16_u00 In h322 x) (p1buc16_u00 In h322 x')
    (p1bucCP00 CF In h322 hrC x (Prod.ext h₁ h₂)) (p1bucCP00 CF In h322 hrC x' (Prod.ext h₁' h₂'))
    (p1CObj00_forget (p1cdTau s) _ _ _ _) (p1CObj00_forget (p1cdTau s) _ _ _ _)
    (p1buc16_00 CF In h322 hrC x (Prod.ext h₁ h₂)).1
    (p1buc16_00 CF In h322 hrC x' (Prod.ext h₁' h₂')).2 k hk' hv g

/-- The case `a₁ = 0 ≠ a₂`. -/
theorem p1buc16_geo01 {s : Fin 3} {j j' : Fin nC} {x : (p1gbΨ D In h322 (.C s j)).O}
    {x' : (p1gbΨ D In h322 (.C s j')).O} {eA eB eC eE : p1Conf3}
    (H : P1bucTr (D.κC s j) (D.κC s j') eA eB eC eE x.down.1.1 x'.down.1.1
      (ntKEta D.CC x.down.1.2) (ntKEta D.CC x'.down.1.2))
    (h₁ : x.down.1.1.1 = 0) (h₂ : x.down.1.1.2 ≠ 0)
    (h₁' : x'.down.1.1.1 = 0) (h₂' : x'.down.1.1.2 ≠ 0)
    {v : (p1bcCB CF In h322 s j).rep.L x} {t : (p1bcCB CF In h322 s j').rep.L x'}
    (hk : ∀ F : Form E2 chain3.X, IsAntiOff jStd chain3.X ntCentre3.fold F →
      repC F (v.1.down : (ntFib D.CC) 0).1 → ∃ (F' : Form E2 chain3.X) (V' : (ntFib D.CC) 0),
        repC F' V'.1 ∧
        (t.1.down : (ntFib D.CC) 0) = p1b3Rho D.CC (p1bcCL D.CC 0 x'.down.1).1 0 V' ∧
        P1bucCond (p1bxTg (D.κC s j) (D.κC s j')) (p1bxMd eA) (p1bxMd eB) (p1bxMd eC) (p1bxMd eE)
          x.down.1.1 x'.down.1.1 (p1byU (ntKEta D.CC x.down.1.2)) (p1byU (ntKEta D.CC x'.down.1.2))
          (p1bucL (ntKEta D.CC x.down.1.2) F) (p1bucL (ntKEta D.CC x'.down.1.2) F'))
    {ζ : Form E2 (p1bz7Ob D (.C s j) x).dom} (hv : (RC (.C s j) x).Rep v ζ)
    (g : (p1bz7Ob D (.C s j) x).Iso (p1bz7Ob D (.C s j') x')) :
    (RC (.C s j') x').Rep t (g.symm.φ.pullbackForm ζ) := by
  obtain ⟨k, hkf⟩ := p1buc15_iso01 D.hL H (p1cdTau s) h₁ h₂ h₂' (p1co_half₂ (p1cuPt x.down))
    (p1co_half₂ (p1cuPt x'.down)) ((D.hRC s j).adm _ (p1co_lt (p1cuPt x.down)))
    ((D.hRC s j').adm _ (p1co_lt (p1cuPt x'.down))) (p1bwtOb01_stable In h322 h₂)
    (p1bwtOb01_stable In h322 h₂')
  rw [p1bwtC_rep_01 CF In h322 hrC h₁ h₂ hrN hrT, p1bwtCP01_eq] at hv
  rw [p1bwtC_rep_01 CF In h322 hrC h₁' h₂' hrN hrT, p1bwtCP01_eq]
  have hk' : ∀ F : Form E2 chain3.X, IsAntiOff jStd chain3.X ntCentre3.fold F →
      repC F (v.1.down : (ntFib D.CC) 0).1 → ∃ (F' : Form E2 chain3.X) (V' : (ntFib D.CC) 0),
        repC F' V'.1 ∧
        (t.1.down : (ntFib D.CC) 0) = p1b3Rho D.CC (p1bcCL D.CC 0 x'.down.1).1 0 V' ∧
        k.φ.pullbackForm (p1bucM (D.κC s j)
            (p1cgGl01 (p1byU (ntKEta D.CC x.down.1.2)) stdCutoff x.down.1.1.2)
          (p1byTwo (p1byCmp 0 (p1bucL (ntKEta D.CC x.down.1.2) F))
            (p1byRot (p1bucPf x.down.1.1.2 (p1cgW2 (p1byU (ntKEta D.CC x.down.1.2)))
              (p1byPull1 (p1bucL (ntKEta D.CC x.down.1.2) F)))))) =
          p1bucM (D.κC s j') (p1cgGl01 (p1byU (ntKEta D.CC x'.down.1.2)) stdCutoff x'.down.1.1.2)
          (p1byTwo (p1byCmp 0 (p1bucL (ntKEta D.CC x'.down.1.2) F'))
            (p1byRot (p1bucPf x'.down.1.1.2 (p1cgW2 (p1byU (ntKEta D.CC x'.down.1.2)))
              (p1byPull1 (p1bucL (ntKEta D.CC x'.down.1.2) F'))))) := fun F hF hr => by
    obtain ⟨F', V', a1, a2, a3⟩ := hk F hF hr
    exact ⟨F', V', a1, a2, hkf _ _ a3⟩
  exact p1buc16_abs (h := fun Φ => p1byTwo (p1byCmp 0 Φ)
      (p1byRot (p1bucPf x.down.1.1.2 (p1cgW2 (p1byU (ntKEta D.CC x.down.1.2))) (p1byPull1 Φ))))
    (h' := fun Φ => p1byTwo (p1byCmp 0 Φ)
      (p1byRot (p1bucPf x'.down.1.1.2 (p1cgW2 (p1byU (ntKEta D.CC x'.down.1.2))) (p1byPull1 Φ))))
    (p1bwtOb01_eq In h322 h₁ h₂)
    (p1bwtOb01_eq In h322 h₁' h₂') (p1bwtCP01_u In h322 h₂) (p1bwtCP01_u In h322 h₂')
    (p1bwtCP01 CF In h322 hrC h₁ h₂) (p1bwtCP01 CF In h322 hrC h₁' h₂')
    (p1bwtOb01_stable In h322 h₂) (p1bwtOb01_stable In h322 h₂')
    (p1buc14_01 CF In h322 hrC x h₁ h₂).1 (p1buc14_01 CF In h322 hrC x' h₁' h₂').2 k hk' hv g

/-- The case `a₁ ≠ 0 = a₂`. -/
theorem p1buc16_geo10 {s : Fin 3} {j j' : Fin nC} {x : (p1gbΨ D In h322 (.C s j)).O}
    {x' : (p1gbΨ D In h322 (.C s j')).O} {eA eB eC eE : p1Conf3}
    (H : P1bucTr (D.κC s j) (D.κC s j') eA eB eC eE x.down.1.1 x'.down.1.1
      (ntKEta D.CC x.down.1.2) (ntKEta D.CC x'.down.1.2))
    (h₁ : x.down.1.1.1 ≠ 0) (h₂ : x.down.1.1.2 = 0)
    (h₁' : x'.down.1.1.1 ≠ 0) (h₂' : x'.down.1.1.2 = 0)
    {v : (p1bcCB CF In h322 s j).rep.L x} {t : (p1bcCB CF In h322 s j').rep.L x'}
    (hk : ∀ F : Form E2 chain3.X, IsAntiOff jStd chain3.X ntCentre3.fold F →
      repC F (v.1.down : (ntFib D.CC) 0).1 → ∃ (F' : Form E2 chain3.X) (V' : (ntFib D.CC) 0),
        repC F' V'.1 ∧
        (t.1.down : (ntFib D.CC) 0) = p1b3Rho D.CC (p1bcCL D.CC 0 x'.down.1).1 0 V' ∧
        P1bucCond (p1bxTg (D.κC s j) (D.κC s j')) (p1bxMd eA) (p1bxMd eB) (p1bxMd eC) (p1bxMd eE)
          x.down.1.1 x'.down.1.1 (p1byU (ntKEta D.CC x.down.1.2)) (p1byU (ntKEta D.CC x'.down.1.2))
          (p1bucL (ntKEta D.CC x.down.1.2) F) (p1bucL (ntKEta D.CC x'.down.1.2) F'))
    {ζ : Form E2 (p1bz7Ob D (.C s j) x).dom} (hv : (RC (.C s j) x).Rep v ζ)
    (g : (p1bz7Ob D (.C s j) x).Iso (p1bz7Ob D (.C s j') x')) :
    (RC (.C s j') x').Rep t (g.symm.φ.pullbackForm ζ) := by
  obtain ⟨k, hkf⟩ := p1buc15_iso10 D.hL H (p1cdTau s) h₁ h₂ h₁' (p1co_half₁ (p1cuPt x.down))
    (p1co_half₁ (p1cuPt x'.down)) ((D.hRC s j).adm _ (p1co_lt (p1cuPt x.down)))
    ((D.hRC s j').adm _ (p1co_lt (p1cuPt x'.down)))
    (p1CObj10_forget _ _ _ _ _ _) (p1CObj10_forget _ _ _ _ _ _)
  rw [p1buc16_rep10 CF In h322 hrC hrN hrT h₁ h₂] at hv
  rw [p1buc16_rep10 CF In h322 hrC hrN hrT h₁' h₂']
  have hk' : ∀ F : Form E2 chain3.X, IsAntiOff jStd chain3.X ntCentre3.fold F →
      repC F (v.1.down : (ntFib D.CC) 0).1 → ∃ (F' : Form E2 chain3.X) (V' : (ntFib D.CC) 0),
        repC F' V'.1 ∧
        (t.1.down : (ntFib D.CC) 0) = p1b3Rho D.CC (p1bcCL D.CC 0 x'.down.1).1 0 V' ∧
        k.φ.pullbackForm (p1bucM (D.κC s j)
            (p1cgGl10 (p1byU (ntKEta D.CC x.down.1.2)) stdCutoff x.down.1.1.1)
          (p1bucGf x.down.1.1.1 (p1byU (ntKEta D.CC x.down.1.2))
            (p1bucL (ntKEta D.CC x.down.1.2) F))) =
          p1bucM (D.κC s j') (p1cgGl10 (p1byU (ntKEta D.CC x'.down.1.2)) stdCutoff x'.down.1.1.1)
          (p1bucGf x'.down.1.1.1 (p1byU (ntKEta D.CC x'.down.1.2))
            (p1bucL (ntKEta D.CC x'.down.1.2) F')) := fun F hF hr => by
    obtain ⟨F', V', a1, a2, a3⟩ := hk F hF hr
    exact ⟨F', V', a1, a2, hkf _ _ a3⟩
  exact p1buc16_abs (h := fun Φ => p1bucGf x.down.1.1.1 (p1byU (ntKEta D.CC x.down.1.2)) Φ)
    (h' := fun Φ => p1bucGf x'.down.1.1.1 (p1byU (ntKEta D.CC x'.down.1.2)) Φ)
    (p1buc16_ob10 In h322 x h₁ h₂)
    (p1buc16_ob10 In h322 x' h₁' h₂') (p1buc16_u10 In h322 x h₁) (p1buc16_u10 In h322 x' h₁')
    (p1bucCP10 CF In h322 hrC x h₁ h₂) (p1bucCP10 CF In h322 hrC x' h₁' h₂')
    (p1CObj10_forget _ _ _ _ _ _) (p1CObj10_forget _ _ _ _ _ _)
    (p1buc14_10 CF In h322 hrC x h₁ h₂).1 (p1buc14_10 CF In h322 hrC x' h₁' h₂').2 k hk' hv g

/-- The case `a₁, a₂ ≠ 0`. -/
theorem p1buc16_geo11 {s : Fin 3} {j j' : Fin nC} {x : (p1gbΨ D In h322 (.C s j)).O}
    {x' : (p1gbΨ D In h322 (.C s j')).O} {eA eB eC eE : p1Conf3}
    (H : P1bucTr (D.κC s j) (D.κC s j') eA eB eC eE x.down.1.1 x'.down.1.1
      (ntKEta D.CC x.down.1.2) (ntKEta D.CC x'.down.1.2))
    (h₁ : x.down.1.1.1 ≠ 0) (h₂ : x.down.1.1.2 ≠ 0)
    (h₁' : x'.down.1.1.1 ≠ 0) (h₂' : x'.down.1.1.2 ≠ 0)
    {v : (p1bcCB CF In h322 s j).rep.L x} {t : (p1bcCB CF In h322 s j').rep.L x'}
    (hk : ∀ F : Form E2 chain3.X, IsAntiOff jStd chain3.X ntCentre3.fold F →
      repC F (v.1.down : (ntFib D.CC) 0).1 → ∃ (F' : Form E2 chain3.X) (V' : (ntFib D.CC) 0),
        repC F' V'.1 ∧
        (t.1.down : (ntFib D.CC) 0) = p1b3Rho D.CC (p1bcCL D.CC 0 x'.down.1).1 0 V' ∧
        P1bucCond (p1bxTg (D.κC s j) (D.κC s j')) (p1bxMd eA) (p1bxMd eB) (p1bxMd eC) (p1bxMd eE)
          x.down.1.1 x'.down.1.1 (p1byU (ntKEta D.CC x.down.1.2)) (p1byU (ntKEta D.CC x'.down.1.2))
          (p1bucL (ntKEta D.CC x.down.1.2) F) (p1bucL (ntKEta D.CC x'.down.1.2) F'))
    {ζ : Form E2 (p1bz7Ob D (.C s j) x).dom} (hv : (RC (.C s j) x).Rep v ζ)
    (g : (p1bz7Ob D (.C s j) x).Iso (p1bz7Ob D (.C s j') x')) :
    (RC (.C s j') x').Rep t (g.symm.φ.pullbackForm ζ) := by
  obtain ⟨k, hkf⟩ := p1buc15_iso11 D.hL H (p1cdTau s) h₁ h₂ h₁' h₂'
    (p1co_half₁ (p1cuPt x.down)) (p1co_half₂ (p1cuPt x.down))
    (p1co_half₁ (p1cuPt x'.down)) (p1co_half₂ (p1cuPt x'.down))
    ((D.hRC s j).adm _ (p1co_lt (p1cuPt x.down)))
    ((D.hRC s j').adm _ (p1co_lt (p1cuPt x'.down)))
    (p1bvObC_stable In h322 h₁ h₂) (p1bvObC_stable In h322 h₁' h₂')
  rw [p1bvC_rep_ne CF In h322 hrC h₁ h₂ hrN hrT, p1bvCP_eq] at hv
  rw [p1bvC_rep_ne CF In h322 hrC h₁' h₂' hrN hrT, p1bvCP_eq]
  have hk' : ∀ F : Form E2 chain3.X, IsAntiOff jStd chain3.X ntCentre3.fold F →
      repC F (v.1.down : (ntFib D.CC) 0).1 → ∃ (F' : Form E2 chain3.X) (V' : (ntFib D.CC) 0),
        repC F' V'.1 ∧
        (t.1.down : (ntFib D.CC) 0) = p1b3Rho D.CC (p1bcCL D.CC 0 x'.down.1).1 0 V' ∧
        k.φ.pullbackForm (p1bucM (X := sphere3) (D.κC s j)
            (p1cgGl11 (p1byU (ntKEta D.CC x.down.1.2)) stdCutoff x.down.1.1.1 x.down.1.1.2)
          (p1bucGl x.down.1.1.1 x.down.1.1.2 (p1byU (ntKEta D.CC x.down.1.2))
            (p1bucL (ntKEta D.CC x.down.1.2) F))) =
          p1bucM (X := sphere3) (D.κC s j')
              (p1cgGl11 (p1byU (ntKEta D.CC x'.down.1.2)) stdCutoff x'.down.1.1.1 x'.down.1.1.2)
          (p1bucGl x'.down.1.1.1 x'.down.1.1.2 (p1byU (ntKEta D.CC x'.down.1.2))
            (p1bucL (ntKEta D.CC x'.down.1.2) F')) := fun F hF hr => by
    obtain ⟨F', V', a1, a2, a3⟩ := hk F hF hr
    exact ⟨F', V', a1, a2, hkf _ _ a3⟩
  exact p1buc16_abs (h := fun Φ =>
      p1bucGl x.down.1.1.1 x.down.1.1.2 (p1byU (ntKEta D.CC x.down.1.2)) Φ) (h' := fun Φ =>
      p1bucGl x'.down.1.1.1 x'.down.1.1.2 (p1byU (ntKEta D.CC x'.down.1.2)) Φ)
    (p1bvObC_eq In h322 h₁ h₂)
    (p1bvObC_eq In h322 h₁' h₂') (p1bvCP_u In h322 h₁ h₂) (p1bvCP_u In h322 h₁' h₂')
    (p1bvCP CF In h322 hrC h₁ h₂) (p1bvCP CF In h322 hrC h₁' h₂')
    (p1bvObC_stable In h322 h₁ h₂) (p1bvObC_stable In h322 h₁' h₂')
    (p1buc14_11 CF In h322 hrC x h₁ h₂).1 (p1buc14_11 CF In h322 hrC x' h₁' h₂').2 k hk' hv g

/-- **The pull-back of represented forms between two corner charts.** -/
theorem p1buc16_geo {s : Fin 3} {j j' : Fin nC} {x : (p1gbΨ D In h322 (.C s j)).O}
    {x' : (p1gbΨ D In h322 (.C s j')).O} {eA eB eC eE : p1Conf3}
    (H : P1bucTr (D.κC s j) (D.κC s j') eA eB eC eE x.down.1.1 x'.down.1.1
      (ntKEta D.CC x.down.1.2) (ntKEta D.CC x'.down.1.2))
    {v : (p1bcCB CF In h322 s j).rep.L x} {t : (p1bcCB CF In h322 s j').rep.L x'}
    (hk : ∀ F : Form E2 chain3.X, IsAntiOff jStd chain3.X ntCentre3.fold F →
      repC F (v.1.down : (ntFib D.CC) 0).1 → ∃ (F' : Form E2 chain3.X) (V' : (ntFib D.CC) 0),
        repC F' V'.1 ∧
        (t.1.down : (ntFib D.CC) 0) = p1b3Rho D.CC (p1bcCL D.CC 0 x'.down.1).1 0 V' ∧
        P1bucCond (p1bxTg (D.κC s j) (D.κC s j')) (p1bxMd eA) (p1bxMd eB) (p1bxMd eC) (p1bxMd eE)
          x.down.1.1 x'.down.1.1 (p1byU (ntKEta D.CC x.down.1.2)) (p1byU (ntKEta D.CC x'.down.1.2))
          (p1bucL (ntKEta D.CC x.down.1.2) F) (p1bucL (ntKEta D.CC x'.down.1.2) F'))
    {ζ : Form E2 (p1bz7Ob D (.C s j) x).dom} (hv : (RC (.C s j) x).Rep v ζ)
    (g : (p1bz7Ob D (.C s j) x).Iso (p1bz7Ob D (.C s j') x')) :
    (RC (.C s j') x').Rep t (g.symm.φ.pullbackForm ζ) := by
  have z₁ := H.geo.z₁
  have z₂ := H.geo.z₂
  by_cases h₁ : x.down.1.1.1 = 0
  · by_cases h₂ : x.down.1.1.2 = 0
    · exact p1buc16_geo00 CF In h322 hrC hrN hrT H h₁ h₂ (z₁.2 h₁) (z₂.2 h₂) hk hv g
    · exact p1buc16_geo01 CF In h322 hrC hrN hrT H h₁ h₂ (z₁.2 h₁) (fun h => h₂ (z₂.1 h)) hk hv g
  · by_cases h₂ : x.down.1.1.2 = 0
    · exact p1buc16_geo10 CF In h322 hrC hrN hrT H h₁ h₂ (fun h => h₁ (z₁.1 h)) (z₂.2 h₂) hk hv g
    · exact p1buc16_geo11 CF In h322 hrC hrN hrT H
        h₁ h₂ (fun h => h₁ (z₁.1 h)) (fun h => h₂ (z₂.1 h)) hk hv g

end Geo

end C

end GWMemoir
