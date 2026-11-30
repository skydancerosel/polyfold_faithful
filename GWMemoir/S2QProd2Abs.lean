import GWMemoir.S2QJ3Pair

/-!
# Index additivity for a section conjugate to a product

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118),
Proposition 4.25 (p. 121) and Proposition 4.8 (p. 104), in the form used for product targets
`Q = Q₁ × Q₂`: the section `f_u` on a ball is conjugate, by sc-isomorphisms `Φ` of the section
spaces and `Ψ` of the fibres, to the product `f₁ × f₂` of the sections of the factors.  This file
states that step for arbitrary sc-Banach spaces, with no reference to the target: then the
linearizations are conjugate, and the index of `f_u` is the sum of the indices of the factors.

* `ProdSplit`: the conjugation `Ψ (f x) = (f₁ (Φ x)₁, f₂ (Φ x)₂)` on the ball of radius `r`,
  with `Φ` mapping that ball into the balls of radius `r₁`, `r₂`;
* **`derivOpAt_prodSplit`**: `D f(x) = Ψ⁻¹ ∘ (D f₁ × D f₂) ∘ Φ` at every smooth point;
* **`index_prodSplit`**, **`prop_4_23_prodSplit`**, **`prop_4_8_prodSplit`**: index `n₁ + n₂`
  and Propositions 4.23 and 4.8 on the ball;
* **`derivOpAt_j2F_index_of_prodSplit`**: on `S² × S²` with `J₁ ⊕ J₂` the conjugation of
  `GWMemoir.S2Q.j2F_split` is an instance, which gives `GWMemoir.S2Q.derivOpAt_j2F_index` again.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

/-- **`f` is conjugate to `f₁ × f₂` on the ball of radius `r`.** -/
def ProdSplit {E F E₁ F₁ E₂ F₂ : ScBanach} (Φ : ScIso E (E₁.prod E₂)) (Ψ : ScIso F (F₁.prod F₂))
    (f : E 0 → F 0) (f₁ : E₁ 0 → F₁ 0) (f₂ : E₂ 0 → F₂ 0) (r r₁ r₂ : ℝ) : Prop :=
  ∀ x ∈ ball (0 : E 0) r, ‖(Φ 0 x).1‖ < r₁ ∧ ‖(Φ 0 x).2‖ < r₂ ∧
    Ψ 0 (f x) = (f₁ (Φ 0 x).1, f₂ (Φ 0 x).2)

section Abs

variable {E F E₁ F₁ E₂ F₂ : ScBanach} {f : E 0 → F 0} {f₁ : E₁ 0 → F₁ 0} {f₂ : E₂ 0 → F₂ 0}
  (hmem : ∀ m (x : E m), f (E.toBase m x) ∈ range (F.toBase m))
  (hcd : ∀ m, ContDiff ℝ ∞ (levelMap f m))
  (hmem₁ : ∀ m (x : E₁ m), f₁ (E₁.toBase m x) ∈ range (F₁.toBase m))
  (hcd₁ : ∀ m, ContDiff ℝ ∞ (levelMap f₁ m))
  (hmem₂ : ∀ m (x : E₂ m), f₂ (E₂.toBase m x) ∈ range (F₂.toBase m))
  (hcd₂ : ∀ m, ContDiff ℝ ∞ (levelMap f₂ m))
  (Φ : ScIso E (E₁.prod E₂)) (Ψ : ScIso F (F₁.prod F₂)) {r r₁ r₂ : ℝ}

omit Ψ in
lemma toBase_prodIso (m : ℕ) (x : E m) :
    E₁.toBase m (Φ m x).1 = (Φ 0 (E.toBase m x)).1 ∧
      E₂.toBase m (Φ m x).2 = (Φ 0 (E.toBase m x)).2 := by
  have e := Φ.toBase_comm m x
  rw [ScBanach.prod_toBase] at e
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

variable {Φ Ψ}

lemma prodSplit_lvlSet (h : ProdSplit Φ Ψ f f₁ f₂ r r₁ r₂) {x : E 1}
    (hx : x ∈ E.lvlSet (ball 0 r) 1) :
    (Φ 1 x).1 ∈ E₁.lvlSet (ball 0 r₁) 1 ∧ (Φ 1 x).2 ∈ E₂.lvlSet (ball 0 r₂) 1 := by
  obtain ⟨h1, h2, -⟩ := h _ hx
  obtain ⟨e1, e2⟩ := toBase_prodIso Φ 1 x
  rw [ScBanach.mem_lvlSet, ScBanach.mem_lvlSet, e1, e2]
  exact ⟨mem_ball_zero_iff.2 h1, mem_ball_zero_iff.2 h2⟩

omit Ψ in
lemma prodIso_smooth {x : E 1} (hs : x ∈ E.smoothLvl 1) :
    (Φ 1 x).1 ∈ E₁.smoothLvl 1 ∧ (Φ 1 x).2 ∈ E₂.smoothLvl 1 := by
  have hs' : E.toBase 1 x ∈ E.smooth := hs
  obtain ⟨e1, e2⟩ := toBase_prodIso Φ 1 x
  refine ⟨?_, ?_⟩
  · change E₁.toBase 1 (Φ 1 x).1 ∈ E₁.smooth
    rw [e1]
    refine E₁.mem_smooth_iff.2 fun m => ?_
    obtain ⟨y, hy⟩ := E.mem_smooth_iff.1 hs' m
    exact ⟨(Φ m y).1, by rw [(toBase_prodIso Φ m y).1, hy]⟩
  · change E₂.toBase 1 (Φ 1 x).2 ∈ E₂.smooth
    rw [e2]
    refine E₂.mem_smooth_iff.2 fun m => ?_
    obtain ⟨y, hy⟩ := E.mem_smooth_iff.1 hs' m
    exact ⟨(Φ m y).2, by rw [(toBase_prodIso Φ m y).2, hy]⟩

include hcd in
lemma hasFDerivAt_ncLoc (p : E 0) : HasFDerivAt f (fderiv ℝ f p) p := by
  have h := ((hcd 0).differentiable (by simp)) p
  rw [funext (levelMap_zero _)] at h
  exact h.hasFDerivAt

include hmem hcd hmem₁ hcd₁ hmem₂ hcd₂ in
/-- **The linearization of `f` is the conjugate of the direct sum of the linearizations of
`f₁` and `f₂`.** -/
theorem derivOpAt_prodSplit (h : ProdSplit Φ Ψ f f₁ f₂ r r₁ r₂) {x : E 1}
    (hx : x ∈ E.lvlSet (ball 0 r) 1) (hs : x ∈ E.smoothLvl 1) :
    derivOpAt (ncLoc_isScSmooth hmem hcd isOpen_ball) hx hs =
      Ψ.symm.toScOperator.comp
        (((derivOpAt (ncLoc_isScSmooth hmem₁ hcd₁ isOpen_ball) (prodSplit_lvlSet h hx).1
            (prodIso_smooth hs).1).prodMap
          (derivOpAt (ncLoc_isScSmooth hmem₂ hcd₂ isOpen_ball) (prodSplit_lvlSet h hx).2
            (prodIso_smooth hs).2)).comp Φ.toScOperator) := by
  set p := E.toBase 1 x
  set Φ' := (Φ 0).toContinuousLinearMap
  set Ψi := (Ψ 0).symm.toContinuousLinearMap
  set D1 := derivOpAt (ncLoc_isScSmooth hmem₁ hcd₁ isOpen_ball) (prodSplit_lvlSet h hx).1
    (prodIso_smooth hs).1
  set D2 := derivOpAt (ncLoc_isScSmooth hmem₂ hcd₂ isOpen_ball) (prodSplit_lvlSet h hx).2
    (prodIso_smooth hs).2
  obtain ⟨e1, e2⟩ := toBase_prodIso Φ 1 x
  have hp : p ∈ ball 0 r := hx
  have E0 := ncLoc_fderiv_levelMap hmem hcd isOpen_ball (ncLoc_isScSmooth hmem hcd isOpen_ball)
    hx hs 0 (p₀ := p) rfl
  have E1 := ncLoc_fderiv_levelMap hmem₁ hcd₁ isOpen_ball
    (ncLoc_isScSmooth hmem₁ hcd₁ isOpen_ball) (prodSplit_lvlSet h hx).1 (prodIso_smooth hs).1 0
    (p₀ := (Φ' p).1) e1.symm
  have E2 := ncLoc_fderiv_levelMap hmem₂ hcd₂ isOpen_ball
    (ncLoc_isScSmooth hmem₂ hcd₂ isOpen_ball) (prodSplit_lvlSet h hx).2 (prodIso_smooth hs).2 0
    (p₀ := (Φ' p).2) e2.symm
  rw [funext (levelMap_zero _)] at E0 E1 E2
  have hF1 := hasFDerivAt_ncLoc hcd₁ (Φ' p).1
  have hF2 := hasFDerivAt_ncLoc hcd₂ (Φ' p).2
  have hg := Ψi.hasFDerivAt.comp p
    ((hF1.comp p (hasFDerivAt_fst.comp p Φ'.hasFDerivAt)).prodMk
      (hF2.comp p (hasFDerivAt_snd.comp p Φ'.hasFDerivAt)))
  have heq : f =ᶠ[𝓝 p] fun y => Ψi (f₁ (Φ' y).1, f₂ (Φ' y).2) := by
    filter_upwards [isOpen_ball.mem_nhds hp] with y hy
    change f y = (Ψ 0).symm (f₁ (Φ 0 y).1, f₂ (Φ 0 y).2)
    rw [← (h y hy).2.2, ContinuousLinearEquiv.symm_apply_apply]
  refine ScOperator.ext_base ?_
  rw [← E0, (hg.congr_of_eventuallyEq heq).fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  change Ψi ((fderiv ℝ f₁ (Φ' p).1) (Φ' v).1, (fderiv ℝ f₂ (Φ' p).2) (Φ' v).2) =
    Ψi ((D1 0) (Φ' v).1, (D2 0) (Φ' v).2)
  rw [E1, E2]

variable {n₁ n₂ : ℤ}
  (h₁ : ∀ (x : E₁ 1) (hx : x ∈ E₁.lvlSet (ball 0 r₁) 1) (hs : x ∈ E₁.smoothLvl 1),
    IsScFredholm (derivOpAt (ncLoc_isScSmooth hmem₁ hcd₁ isOpen_ball) hx hs) ∧
      scIndex (derivOpAt (ncLoc_isScSmooth hmem₁ hcd₁ isOpen_ball) hx hs) = n₁)
  (h₂ : ∀ (x : E₂ 1) (hx : x ∈ E₂.lvlSet (ball 0 r₂) 1) (hs : x ∈ E₂.smoothLvl 1),
    IsScFredholm (derivOpAt (ncLoc_isScSmooth hmem₂ hcd₂ isOpen_ball) hx hs) ∧
      scIndex (derivOpAt (ncLoc_isScSmooth hmem₂ hcd₂ isOpen_ball) hx hs) = n₂)

include h₁ h₂ in
/-- **Index additivity**: at every smooth point of the ball the linearization of `f` is
sc-Fredholm of index `n₁ + n₂`. -/
theorem index_prodSplit (h : ProdSplit Φ Ψ f f₁ f₂ r r₁ r₂) {x : E 1}
    (hx : x ∈ E.lvlSet (ball 0 r) 1) (hs : x ∈ E.smoothLvl 1) :
    IsScFredholm (derivOpAt (ncLoc_isScSmooth hmem hcd isOpen_ball) hx hs) ∧
      scIndex (derivOpAt (ncLoc_isScSmooth hmem hcd isOpen_ball) hx hs) = n₁ + n₂ := by
  obtain ⟨a1, a2⟩ := h₁ _ (prodSplit_lvlSet h hx).1 (prodIso_smooth hs).1
  obtain ⟨a3, a4⟩ := h₂ _ (prodSplit_lvlSet h hx).2 (prodIso_smooth hs).2
  obtain ⟨a5, a6⟩ := ineg_prodMap_isScFredholm a1 a3
  obtain ⟨a7, a8⟩ := S2DegLin.S2J.isScFredholm_comp_scIso' a5 Φ
  obtain ⟨a9, a10⟩ := isScFredholm_scIso_comp a7 Ψ.symm
  rw [derivOpAt_prodSplit hmem hcd hmem₁ hcd₁ hmem₂ hcd₂ h hx hs]
  exact ⟨a9, by rw [a10, a8, a6, a2, a4]⟩

include hmem hcd h₁ h₂ in
theorem fderiv_isFredholm_prodSplit (h : ProdSplit Φ Ψ f f₁ f₂ r r₁ r₂) (m : ℕ) (p₀ : E m)
    (hp : E.toBase m p₀ ∈ ball 0 r) (hsm : E.toBase m p₀ ∈ E.smooth) :
    (fderiv ℝ (levelMap f m) p₀).IsFredholm := by
  obtain ⟨x, hx1⟩ := (E.mem_smooth_iff.1 hsm) 1
  have hx : x ∈ E.lvlSet (ball 0 r) 1 := by rw [ScBanach.mem_lvlSet, hx1]; exact hp
  have hs : x ∈ E.smoothLvl 1 := by
    change E.toBase 1 x ∈ (E.smooth : Set (E 0))
    rw [hx1]; exact hsm
  rw [ncLoc_fderiv_levelMap hmem hcd isOpen_ball (ncLoc_isScSmooth hmem hcd isOpen_ball) hx hs m
    hx1.symm]
  obtain ⟨s⟩ := (index_prodSplit hmem hcd hmem₁ hcd₁ hmem₂ hcd₂ h₁ h₂ h hx hs).1
  exact s.isFredholm m

include h₁ h₂ in
/-- **Memoir Proposition 4.23, p. 118, on the ball**, with index `n₁ + n₂`. -/
theorem prop_4_23_prodSplit (h : ProdSplit Φ Ψ f f₁ f₂ r r₁ r₂) :
    Prop_4_23 (ball 0 r) f ⊥ ⊤ (ncLoc_isScSmooth hmem hcd isOpen_ball) := by
  refine ⟨⟨fun x hx hs => (index_prodSplit hmem hcd hmem₁ hcd₁ hmem₂ hcd₂ h₁ h₂ h hx hs).1,
    fun x hx hs x' hx' hs' => ?_⟩, ncLoc_prop_4_23_2 hcd,
    ncLoc_prop_4_23_3_of hmem hcd isOpen_ball
      (fderiv_isFredholm_prodSplit hmem hcd hmem₁ hcd₁ hmem₂ hcd₂ h₁ h₂ h)⟩
  rw [(index_prodSplit hmem hcd hmem₁ hcd₁ hmem₂ hcd₂ h₁ h₂ h hx hs).2,
    (index_prodSplit hmem hcd hmem₁ hcd₁ hmem₂ hcd₂ h₁ h₂ h hx' hs').2]

include hmem hcd h₁ h₂ in
/-- **Memoir Proposition 4.8, p. 104, on the ball**, from Proposition 4.25 on the whole space. -/
theorem prop_4_8_prodSplit (h : ProdSplit Φ Ψ f f₁ f₂ r r₁ r₂) (hr : 0 < r)
    (h425 : Prop_4_25 univ f ⊥ ⊤) : Prop_4_8 (ball 0 r) f :=
  ncLoc_prop_4_8 isOpen_ball (mem_ball_self hr) (ncLoc_isScSmooth hmem hcd isOpen_ball)
    (prop_4_23_prodSplit hmem hcd hmem₁ hcd₁ hmem₂ hcd₂ h₁ h₂ h)
    (ncLoc_prop_4_25 hmem hcd isOpen_ball h425)

end Abs

/-! ## `S² × S²` as an instance -/

section Inst

variable (J₁ J₂ : AlmostComplexStructure E2 S2) {u₁ u₂ : sphere3.S → S2}
  (hu₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₁) (hu₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₂)
  {B : SectionAtlas (E := E4) sphere3 (uPair u₁ u₂)} (hB : DiscsInCharts B) (G : GlueData B)
  (G₁ : GlueData (pkFst B)) (G₂ : GlueData (pkSnd B))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The conjugation `GWMemoir.S2Q.j2F_split` is a `ProdSplit`. -/
theorem j2F_prodSplit :
    ProdSplit (pkSecIso hu₁ hu₂ hB δ h0 hmono) (j2FibIso J₁ J₂ hu₁ hu₂ hB δ h0 hmono)
      (j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono) (j21F J₁ hu₁ hB G₁ δ h0 hmono)
      (j22F J₂ hu₂ hB G₂ δ h0 hmono) (j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono)
      (j2rad1 J₁ hu₁ hB) (j2rad2 J₂ hu₂ hB) := fun _ hx =>
  ⟨(j2Rad_spec J₁ J₂ hu₁ hu₂ hB δ h0 hmono hx).2.1,
    (j2Rad_spec J₁ J₂ hu₁ hu₂ hB δ h0 hmono hx).2.2,
    j2F_split J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono hx⟩

include G₁ G₂ in
/-- **`GWMemoir.S2Q.derivOpAt_j2F_index` from index additivity.** -/
theorem derivOpAt_j2F_index_of_prodSplit (hδ : 0 < δ 0) {n₁ n₂ : ℤ}
    (h₁ : S2IdxCentreJ J₁ hu₁ n₁) (h₂ : S2IdxCentreJ J₂ hu₂ n₂)
    {x : (pkSec4 hu₁ hu₂ hB δ h0 hmono) 1}
    (hx : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).lvlSet
      (ball 0 (j2Rad J₁ J₂ hu₁ hu₂ hB δ h0 hmono)) 1)
    (hs : x ∈ (pkSec4 hu₁ hu₂ hB δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (isScSmooth_j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono) hx hs) ∧
      scIndex (derivOpAt (isScSmooth_j2F J₁ J₂ hu₁ hu₂ hB G δ h0 hmono) hx hs) = n₁ + n₂ :=
  index_prodSplit
    (mapsTo_level_qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB G δ h0 hmono)
    (contDiff_levelMap_qF (q2J J₁ J₂) q4LocalAddition (contMDiff_uPair hu₁ hu₂) hB G δ h0 hmono)
    (S2DegLin.mapsTo_level_s2F J₁ hu₁ (pkFst_dic hB) G₁ δ h0 hmono)
    (S2DegLin.contDiff_levelMap_s2F J₁ hu₁ (pkFst_dic hB) G₁ δ h0 hmono)
    (S2DegLin.mapsTo_level_s2F J₂ hu₂ (pkSnd_dic hB) G₂ δ h0 hmono)
    (S2DegLin.contDiff_levelMap_s2F J₂ hu₂ (pkSnd_dic hB) G₂ δ h0 hmono)
    (h₁ (pkFst B) (pkFst_dic hB) G₁ δ h0 hmono hδ) (h₂ (pkSnd B) (pkSnd_dic hB) G₂ δ h0 hmono hδ)
    (j2F_prodSplit J₁ J₂ hu₁ hu₂ hB G G₁ G₂ δ h0 hmono) hx hs

end Inst

end S2Q

end GWMemoir
