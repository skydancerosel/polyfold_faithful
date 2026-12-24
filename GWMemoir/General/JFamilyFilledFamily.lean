import GWMemoir.General.JFamilyFilledIso
import GWMemoir.General.JFamilyCrossFill
import GWMemoir.General.JFamilyLinearizations
import GWMemoir.General.CoreJoinEstimates

/-!
# The filled sections of a path of almost complex structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.4, (4.3)–(4.5), Proposition 4.23; the path is used for the
independence of the almost complex structure.

Let `S` be a smooth field of endomorphisms with `S J = -J S`, and let `J'` be an almost complex structure with `(1 + cS) J' = J (1 + cS)`,
`1 + cS` invertible.  The isomorphisms `Θ(p)` of the fibres given by `1 + cS` transform the filled section `f̂_{J'}` into

`Θ(p) f̂_{J'}(p) = f̂_J(p) + c ĝ_S(p)`.

Therefore the maps `f̂_J + c ĝ_S` have the Fredholm and the compactness properties of `f̂_{J'}`.

## Main results

* `ComplexIso.map_dbar`: the pointwise identity `(1 + cS) ∂̄_{J'} w = ∂̄_J w + c S ∂̄_{-J} w`;
* **`GoodData.fillChange_fill`**: `Θ(p) f̂_{J'}(p) = f̂_J(p) + c ĝ_S(p)`;
* **`GoodData.isScFredholm_fill_add_crossFill`**, **`GoodData.hasCompactLinearizations_fill_add_crossFill`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff βa glTwist)

noncomputable section

namespace GWMemoir.General

open HolAtlas (rd rdInv rd_rdInv rdInv_rd)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {J' J : AlmostComplexStructure E Q}

/-! ## 1. The pointwise identity -/

namespace ComplexIso

variable (B : ComplexIso J' J) (S : AntiField J) {c : ℝ} (hB : ∀ x v, B.map x v = v + c • S.map x v) (L : LocalAddition E Q)

include hB

/-- `(1 + cS) (X + J' Y) = (X + J Y) + c S (X - J Y)`. -/
lemma map_add_J (x : Q) (X Y : E) : B.map x (X + J'.J x Y) = X + J.J x Y + c • S.map x (X + (conjStr J).J x Y) := by
  have h1 : S.map x (X + (conjStr J).J x Y) = S.map x X + J.J x (S.map x Y) := by rw [(S.map x).map_add, S.map_conj]
  rw [map_add, B.comm, hB, hB, h1, (J.J x).map_add, (J.J x).map_smul, smul_add]
  abel

/-- **`(1 + cS) ∂̄_{J'} w = ∂̄_J w + c S ∂̄_{-J} w`** at a point. -/
lemma map_dbar (x : Q) (X Y : E) : B.map x ((1 / 2 : ℝ) • (X + J'.J x Y)) =
    (1 / 2 : ℝ) • (X + J.J x Y) + c • S.map x ((1 / 2 : ℝ) • (X + (conjStr J).J x Y)) := by
  rw [map_smul, map_smul, B.map_add_J S hB, smul_add, smul_comm]

/-- The identity after the parallel transport. -/
lemma conj_dbar {t : TangentBundle 𝓘(ℝ, E) Q} (ht : t ∈ B.units L) (X Y : E) :
    B.conj L t (Ring.inverse (L.transport J' t.proj t.2) ((1 / 2 : ℝ) • (X + J'.J (L.ex t) Y))) =
      Ring.inverse (L.transport J t.proj t.2) ((1 / 2 : ℝ) • (X + J.J (L.ex t) Y)) +
        c • S.crossMap L t (Ring.inverse (L.transport (conjStr J) t.proj t.2) ((1 / 2 : ℝ) • (X + (conjStr J).J (L.ex t) Y))) := by
  have h1 : ∀ b, L.transport J' t.proj t.2 (Ring.inverse (L.transport J' t.proj t.2) b) = b := fun b =>
    congrArg (fun T : E →L[ℝ] E => T b) (Ring.mul_inverse_cancel _ ht.1.2)
  have h2 : ∀ b, L.transport J t.proj t.2 (Ring.inverse (L.transport J t.proj t.2) b) = b := fun b =>
    congrArg (fun T : E →L[ℝ] E => T b) (Ring.mul_inverse_cancel _ ht.2.2)
  change Ring.inverse (L.transport J t.proj t.2) (B.map (L.ex t) (L.transport J' t.proj t.2 _)) = _ + c •
    Ring.inverse (L.transport J t.proj t.2) (S.map (L.ex t) (L.transport J t.proj t.2 _))
  have h3 : L.transport (conjStr J) t.proj t.2 = L.transport J t.proj t.2 := transport_conj J L t.proj t.2
  rw [h1, h3, h2, B.map_dbar S hB]
  exact (map_add _ _ _).trans (congrArg (_ + ·) (map_smul _ c _))

end ComplexIso

/-! ## 2. The sections over the glued surfaces -/

namespace HolAtlas

variable {n : ℕ} {X : NodalSurface n} {u : X.S → Q} {A : HolAtlas (E := E) X u}
  {B : ComplexIso J' J} {S : AntiField J} {c : ℝ} (hB : ∀ x v, B.map x v = v + c • S.map x v) {L : LocalAddition E Q}
  {β : ℝ → ℝ} {a : X.nodes → ℂ} {j' : AlmostComplexStructure E2 X.S} {η : Section E X}

private lemma crTot_eq (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) (ψ : OpenPartialHomeomorph Q E)
    (z : (E × E) × (E × E) × (E × E)) : crTot J L ψ z = rd ψ (tvec ψ z.1).proj
      (Ring.inverse (L.transport J (tvec ψ z.1).proj (tvec ψ z.1).2) ((1 / 2 : ℝ) •
        (dexAt L ψ z.1 z.2.1 + J.J (L.ex (tvec ψ z.1)) (dexAt L ψ z.1 z.2.2)))) := by
  rw [smul_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  rfl

include hB

/-- The identity for the sections over `S`. -/
theorem conj_crSection (z : X.S) (hz : vecAt u η z ∈ B.units L) :
    (B.conj L (vecAt u η z)).comp (crSection u J' L j' η z) = crSection u J L j' η z + c • S.crossSection u L j' η z := by
  by_cases h : z ∈ nodalPts X
  · rw [crSection_node h, crSection_node h, AntiField.crossSection_node h, ContinuousLinearMap.comp_zero, smul_zero, add_zero]
  · ext1 v
    rw [AntiField.crossSection, crSection_off h, crSection_off h, crSection_off h]
    exact B.conj_dbar S hB L hz _ _

private lemma conjRead_crTot {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (z : (E × E) × (E × E) × (E × E)) (h : z.1 ∈ B.readDom L ψ) :
    B.conjRead L ψ z.1 (crTot J' L ψ z) = crTot J L ψ z + c • S.crossRead L ψ z.1 (crTot (conjStr J) L ψ z) := by
  have hs : (tvec ψ z.1).proj ∈ ψ.source := ψ.map_target h.1
  have e : ∀ b : E, rdInv ψ (tvec ψ z.1).proj (rd ψ (tvec ψ z.1).proj b) = b := fun b => rdInv_rd hψ hs b
  have key := B.conj_dbar S hB L h.2 (dexAt L ψ z.1 z.2.1) (dexAt L ψ z.1 z.2.2)
  rw [crTot_eq J', crTot_eq J, crTot_eq (conjStr J)]
  refine (congrArg (fun b => rd ψ (tvec ψ z.1).proj (B.conj L (tvec ψ z.1) b)) (e _)).trans ?_
  refine (congrArg (rd ψ (tvec ψ z.1).proj) key).trans ?_
  refine (map_add (rd ψ (tvec ψ z.1).proj) _ _).trans (congrArg (_ + ·) ((map_smul (rd ψ (tvec ψ z.1).proj) c _).trans ?_))
  exact congrArg (fun b => c • rd ψ (tvec ψ z.1).proj (S.crossMap L (tvec ψ z.1) b)) (e _).symm

/-- The identity on the necks. -/
theorem conjRead_crNeck {x : nodalPts X} {p : ℝ × ℝ}
    (h1 : (A.glueU β a x p, A.glueH β a η x p) ∈ General.exDom L (A.neckQ x))
    (h2 : (A.glueU β a x p, A.glueH β a η x p) ∈ B.readDom L (A.neckQ x)) :
    B.conjRead L (A.neckQ x) (A.glueU β a x p, A.glueH β a η x p) (A.crNeck J' L β a η x p) =
      A.crNeck J L β a η x p + c • A.crossNeck S L β a η x p := by
  set Z : (E × E) × (E × E) × (E × E) := ((A.glueU β a x p, A.glueH β a η x p),
    (fderiv ℝ (A.glueU β a x) p (1, 0), fderiv ℝ (A.glueH β a η x) p (1, 0)),
    (fderiv ℝ (A.glueU β a x) p (0, 1), fderiv ℝ (A.glueH β a η x) p (0, 1))) with hZ
  have k : ∀ J : AlmostComplexStructure E Q, A.crNeck J L β a η x p = crTot J L (A.neckQ x) Z := fun J =>
    (crTot_eq_crModel (z := Z) (A.neckQ_mem x) h1).symm
  have key := conjRead_crTot hB (A.neckQ_mem x) Z h2
  rw [← k J', ← k J, ← k (conjStr J)] at key
  exact key

/-- The identity for the anti-glued parts. -/
theorem nodeRead_antiCR (x : nodalPts X) (p : ℝ × ℝ) :
    A.nodeRead B x (A.antiCR J' β a η x p) = A.antiCR J β a η x p + c • A.antiCross S β a η x p := by
  have hs : u x.1 ∈ (A.neckQ x).source := A.neck_image x _ (A.neck_mem x)
  have e1 : ∀ J : AlmostComplexStructure E Q, rdInv (A.neckQ x) (u x.1) (A.antiCR J β a η x p) =
      rdInv (A.neckQ x) (u x.1) (fderiv ℝ (A.antiGlue β a η x) p (1, 0)) +
        J.J (u x.1) (rdInv (A.neckQ x) (u x.1) (fderiv ℝ (A.antiGlue β a η x) p (0, 1))) := fun J => by
    rw [antiCR, map_add, readJ_apply hs, rdInv_rd (A.neckQ_mem x) hs]
  have e2 : A.antiCR J β a η x p = rd (A.neckQ x) (u x.1) (rdInv (A.neckQ x) (u x.1) (A.antiCR J β a η x p)) :=
    (rd_rdInv (A.neckQ_mem x) hs _).symm
  rw [e2]
  change rd _ _ (B.map _ (rdInv _ _ _)) = _ + c • rd _ _ (S.map _ (rdInv _ _ _))
  rw [e1, e1, e1, B.map_add_J S hB, map_add, map_smul]

/-- **The identity for the sections over `S_a`.** -/
theorem isoGlue_gluedCR (hO : ∀ z, vecAt u η z ∈ B.units L) (h : A.CRAdmissible J L β a j' η)
    (hN : ∀ x, a (nodeOf x) ≠ 0 → ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 (lenAt a x) →
      (A.glueU β a x p, A.glueH β a η x p) ∈ B.readDom L (A.neckQ x)) :
    A.isoGlue B L β a η (A.gluedCR J' L β a j' η) = A.gluedCR J L β a j' η + c • A.gluedCross S L β a j' η := by
  refine Prod.ext (funext fun z => ?_) (funext fun x => funext fun p => ?_)
  · by_cases hz : z ∈ A.glueCore a
    · have e1 : (A.gluedCR J' L β a j' η).1 z = crSection u J' L j' η z := if_pos hz
      have e2 : (A.gluedCR J L β a j' η).1 z = crSection u J L j' η z := if_pos hz
      have e3 : (A.gluedCross S L β a j' η).1 z = S.crossSection u L j' η z := if_pos hz
      rw [isoGlue_core _ hz, e1]
      refine (conj_crSection hB z (hO z)).trans ?_
      rw [← e2, ← e3]; rfl
    · have e0 : (A.isoGlue B L β a η (A.gluedCR J' L β a j' η)).1 z = 0 := if_neg hz
      have e2 : (A.gluedCR J L β a j' η).1 z = 0 := if_neg hz
      have e3 : (A.gluedCross S L β a j' η).1 z = 0 := if_neg hz
      rw [e0]
      change 0 = (A.gluedCR J L β a j' η).1 z + c • (A.gluedCross S L β a j' η).1 z
      rw [e2, e3, smul_zero, add_zero]
  · by_cases hx : a (nodeOf x) ≠ 0 ∧ p.1 ∈ Icc 0 (lenAt a x)
    · have e1 : (A.gluedCR J' L β a j' η).2 x p = A.crNeck J' L β a η x p := if_pos hx
      have e2 : (A.gluedCR J L β a j' η).2 x p = A.crNeck J L β a η x p := if_pos hx
      have e3 : (A.gluedCross S L β a j' η).2 x p = A.crossNeck S L β a η x p := if_pos hx
      rw [isoGlue_neck _ hx.1 hx.2, e1]
      refine (conjRead_crNeck hB (h.neck x hx.1 p hx.2).1 (hN x hx.1 p hx.2)).trans ?_
      rw [← e2, ← e3]; rfl
    · have e0 : (A.isoGlue B L β a η (A.gluedCR J' L β a j' η)).2 x p = 0 := if_neg hx
      have e2 : (A.gluedCR J L β a j' η).2 x p = 0 := if_neg hx
      have e3 : (A.gluedCross S L β a j' η).2 x p = 0 := if_neg hx
      rw [e0]
      change 0 = (A.gluedCR J L β a j' η).2 x p + c • (A.gluedCross S L β a j' η).2 x p
      rw [e2, e3, smul_zero, add_zero]

end HolAtlas

/-! ## 3. The filled sections for good data -/

namespace GoodData

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} {D : GoodData α}
  {β : ℝ → ℝ} (hβ : IsCutoff β) (hU' : D.IsShort J') (hU : D.IsShort J) (B : ComplexIso J' J) (S : AntiField J) {c : ℝ}
  (hB : ∀ x v, B.map x v = v + c • S.map x v)

include hB in
/-- **`Θ(p) f̂_{J'}(p) = f̂_J(p) + c ĝ_S(p)`.** -/
theorem fillChange_fill {p : D.ParSp 0} (hp : p ∈ D.fillDom) :
    fillChange hβ hU' hU B p (fill (J := J') hβ hU' p) = fill (J := J) hβ hU p + c • crossFill hβ hU S p := by
  obtain ⟨h1, h2⟩ := crAdmissible hβ hU hp
  obtain ⟨-, h2'⟩ := crAdmissible hβ hU' hp
  obtain ⟨-, k2, k3⟩ := iso_conditions hβ hU' hU B hp
  symm
  refine eq_fillChange hβ hU' hU B hp ?_ fun x hx r => ?_
  · rw [map_add, map_smul, formOf_fill hβ hU hp, formOf_fill hβ hU' hp, formOf_crossFill hβ hU S hp, map_add, map_smul]
    have e : ∀ {J : AlmostComplexStructure E Q}, D.A.CRAdmissible J D.L β p.1 (D.strAt p) (D.secOf p) →
        D.A.hatTotalGlue β p.1 (D.A.filledCR J D.L β p.1 (D.JJ J) (D.strAt p) (D.secOf p)) =
          D.A.gluedCR J D.L β p.1 (D.strAt p) (D.secOf p) := fun h =>
      HolAtlas.hatTotalGlue_filledCR D.centre.smooth D.centre.matching (D.centre.nonneg 0) (D.centre.lt 0)
        (D.centre.secClass_sec _) D.centre.sep D.isGluingData.disjointNecks hβ hβ.smooth (fun n => (h1 n).1) h
    rw [e h2, e h2', HolAtlas.isoGlue_gluedCR hB k2 h2 k3]
    congr 2
    exact HolAtlas.hatTotalGlue_filledCross D.centre.smooth D.centre.matching (D.centre.nonneg 0)
        (D.centre.lt 0) (D.centre.secClass_sec _) D.centre.sep D.isGluingData.disjointNecks hβ (fun n => (h1 n).1) h2
  · have e : ∀ {J : AlmostComplexStructure E Q}, D.A.CRAdmissible J D.L β p.1 (D.strAt p) (D.secOf p) →
        D.A.hatAntiGlue β p.1 (D.A.filledCR J D.L β p.1 (D.JJ J) (D.strAt p) (D.secOf p)) x r =
          D.A.antiCR J β p.1 (D.secOf p) x r := fun h =>
      HolAtlas.hatAntiGlue_filledCR D.centre.smooth D.centre.matching (D.centre.nonneg 0) (D.centre.lt 0)
        (D.centre.secClass_sec _) D.centre.sep D.isGluingData.disjointNecks hβ hβ.smooth D.deep h1 h hx r
    have e' : D.A.hatAntiGlue β p.1 (D.A.filledCross S D.L β p.1 (D.JJ J) (D.strAt p) (D.secOf p)) x r =
        D.A.antiCross S β p.1 (D.secOf p) x r :=
      HolAtlas.hatAntiGlue_filledCross D.centre.smooth D.centre.matching (D.centre.nonneg 0) (D.centre.lt 0)
        (D.centre.secClass_sec _) D.centre.sep D.isGluingData.disjointNecks hβ D.deep h1 h2 hx r
    rw [map_add, map_smul, HolAtlas.hatAntiGlue_add, formOf_fill hβ hU hp, formOf_fill hβ hU' hp, formOf_crossFill hβ hU S hp,
      e h2, e h2', HolAtlas.nodeRead_antiCR hB]
    exact congrArg (_ + ·) ((HolAtlas.hatAntiGlue_smul c _ x r).trans (congrArg (c • ·) e'))

/-- The isomorphisms `Θ(p)` over an open subset of the domain. -/
lemma isFibreMap_fillChange {N : Set (D.ParSp 0)} (hN : IsOpen N) (hNd : N ⊆ D.fillDom) :
    IsFibreMap N (fillChange hβ hU' hU B) := by
  have h := (p1BvFib_fillChange hβ hU' hU B).mono hN hNd
  exact ⟨h.sm, h.ex⟩

variable {N : Set (D.ParSp 0)} (hN : IsOpen N) (hNd : N ⊆ D.fillDom) (hf' : IsScSmooth N (fill (J := J') hβ hU'))
  (hF : IsScSmooth N fun p => fill (J := J) hβ hU p + c • crossFill hβ hU S p)

include hN hNd hB in
/-- **The linearization of `f̂_J + c ĝ_S` at a smooth point** is sc-Fredholm if that of `f̂_{J'}` is, with the same index. -/
theorem isScFredholm_fill_add_crossFill {x : D.ParSp 1} (hx : x ∈ D.ParSp.lvlSet N 1) (hs : x ∈ D.ParSp.smoothLvl 1)
    (h : IsScFredholm (derivOpAt hf' hx hs)) :
    IsScFredholm (derivOpAt hF hx hs) ∧ scIndex (derivOpAt hF hx hs) = scIndex (derivOpAt hf' hx hs) :=
  isScFredholm_fibreMul hN (isFibreMap_fillChange hβ hU' hU B hN hNd) (isFibreMap_fillChange hβ hU hU' B.symm hN hNd)
    (fun _ hu ξ => fillChange_symm hβ hU' hU B (hNd hu) ξ) (fun _ hu ζ => fillChange_symm hβ hU hU' B.symm (hNd hu) ζ) hf' hF
    (fun _ hp => (fillChange_fill hβ hU' hU B S hB (hNd hp)).symm) hx hs h

include hN hNd hB hf' hF in
/-- **The compactness property of `f̂_J + c ĝ_S`** follows from that of `f̂_{J'}`. -/
theorem hasCompactLinearizations_fill_add_crossFill
    (h : HasCompactLinearizations N (fill (J := J') hβ hU') D.finSub D.etaSub) :
    HasCompactLinearizations N (fun p => fill (J := J) hβ hU p + c • crossFill hβ hU S p) D.finSub D.etaSub :=
  hasCompactLinearizations_fibreMul hN (isFibreMap_fillChange hβ hU' hU B hN hNd) (isFibreMap_fillChange hβ hU hU' B.symm hN hNd)
    (fun _ hu ξ => fillChange_symm hβ hU' hU B (hNd hu) ξ) hf' hF
    (fun _ hp => (fillChange_fill hβ hU' hU B S hB (hNd hp)).symm) finSub_le_smooth h

end GoodData

end GWMemoir.General
