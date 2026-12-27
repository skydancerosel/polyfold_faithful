import SFT.Perturbation.PieceLimitsMap
import SFT.Perturbation.PieceLimitsDropEnds
import SFT.Perturbation.VisibleLimitsGlue

/-!
# A piece of a glued building agrees with the glued building without the trivial floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4, 8 and 12.1; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4, 7 and 8.

`B` is a building, `W` a range of its floors, `C` the building of the kept floors of `W`, and `x`, `x'` are parameters of the two spaces.

* `RemovalData.Match`: the parameters correspond, and the glued maps are equal up to a shift off the parts `{s > ℓ}` of the discs at the punctures of `C`.
* **`RemovalData.exists_agreesAlong`**: then the part of the glued building of `B` which comes from `W` has the same domain as the glued building of `C`, with the same floors, punctures, marked points, orbits and angles, and with the same map up to shifts off the parts `{s > ℓ}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure
open Polyfold Polyfold.CylinderSobolev SFT.Orbit
open GWMemoir.Neck

noncomputable section

namespace SFT

open NodedSurface BuildingDisks BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ}
  {I' : Type} [Finite I'] {Y' : I' → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y')} {hC : C.IsBuilding 3 (δ.δ 0).δ}
  {W : Set (NodedSurface.sigma Y).S} {l h : ℕ} {ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {𝔅' : BuildingDisks C} {L' : BaseLoops C N} {κ : IfacePair C → ℤ} {v₀ : (ZSp δ hB N) 0}
  {Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ}

/-- A marked point does not lie on a trivial cylinder. -/
theorem BuildingData.IsBuilding.not_isTrivialCyl_of_mark {X : NodedSurface} {D : BuildingData H X} {k : ℕ} {δ₁ : OrbitsStar H → ℝ} (hD : D.IsBuilding k δ₁) {p : X.S} (hp : p ∈ D.mark) : ¬ D.IsTrivialCyl p := by
  rintro ⟨-, z, hz, z', hz', -, h, -⟩
  have h1 : p ∈ D.special ∩ connectedComponent p := ⟨Or.inl (Or.inl (Or.inr hp)), mem_connectedComponent⟩
  have h2 : p ∈ D.punct := by
    rw [h] at h1
    rcases h1 with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr hz'
  rcases h2 with (h3 | ⟨w, h3⟩) | (h3 | ⟨w, h3⟩)
  · exact disjoint_left.1 hD.mark_pos hp h3
  · exact disjoint_left.1 hD.free_nodal (Or.inl (Or.inr hp)) h3.mem_nodalPts.1
  · exact disjoint_left.1 hD.neg_mark h3 hp
  · exact disjoint_left.1 hD.free_nodal (Or.inl (Or.inr hp)) h3.mem_nodalPts.2

/-- The closed discs are disjoint, and the coordinates are injective. -/
theorem eq_of_chart_symm_eq (𝔅 : BuildingDisks B) {z z₁ : (NodedSurface.sigma Y).S} (hz : z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) (hz₁ : z₁ ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) {w w₁ : ℂ} (hw : ‖w‖ ≤ 1) (hw₁ : ‖w₁‖ ≤ 1)
    (h : (𝔅.chart z).symm w = (𝔅.chart z₁).symm w₁) : z = z₁ ∧ w = w₁ := by
  have h1 : z = z₁ := by
    by_contra hne
    exact disjoint_left.1 (𝔅.disjoint_disc hz hz₁ hne) ⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩ ⟨w₁, mem_closedBall_zero_iff.2 hw₁, h.symm⟩
  subst h1
  have h2 := (𝔅.isHolChart hz).2
  exact ⟨rfl, (𝔅.chart z).symm.injOn (h2 (mem_closedBall_zero_iff.2 hw)) (h2 (mem_closedBall_zero_iff.2 hw₁)) h⟩

namespace RemovalData

/-- **The parameters `x`, `x'` and the glued maps correspond** off the depth `ℓ`. -/
structure Match (X : RemovalData hB hC W l h ε 𝔅 L 𝔅' L' κ v₀ Λ) (f : ℕ → ℕ) {β : ℝ → ℝ} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))
    {k' : ∀ c, AlmostComplexStructure E2 (Y' c).S} (hk' : ∀ c, (𝔅'.𝒟 c).AgreesOn (k' c)) (x : (GSp δ hB N) 0) (x' : (GSp δ hC N) 0) (ℓ : ℝ) : Prop where
  dom : x ∈ glueDom hB
  dom' : x' ∈ glueDom hC
  next : GluedNextTo (B.Kept W) l h x.1
  r : x'.1 = fun i : Fin C.top => chainPar x.1 (f i) (f (i + 1))
  glue : DropGluing B W l h 𝔅 (gluePar x) k C 𝔅' (gluePar x') k' ε Λ
  angle : ∀ z : IfacePair C, B.IsIface (ε z.1.1) (ε z.1.2) → angleOf δ 𝔅' hC x'.2.2 z.1.1 z.1.2 =
    Prod.map (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) ε z.1.1) (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) ε z.1.2) ⁻¹' angleOf δ 𝔅 hB x.2.2 (ε z.1.1) (ε z.1.2)
  mem : ∀ y ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar x'), y ∉ discPart 𝔅'.chart C.punct ℓ → ε y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x)
  val : ∀ y ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar x'), y ∉ C.punct → y ∉ discPart 𝔅'.chart C.punct ℓ → (glueAt β 𝔅 L hk x (ε y)).2 = (glueAt β 𝔅' L' hk' x' y).2 ∧
    (glueAt β 𝔅 L hk x (ε y)).1 = (glueAt β 𝔅' L' hk' x' y).1 + (gluedShift x.1 (flo hB (ε y)) - gluedShift x'.1 (flo hC y))

variable {X : RemovalData hB hC W l h ε 𝔅 L 𝔅' L' κ v₀ Λ} {f : ℕ → ℕ} (F : KeptFloors (B.Kept W) l h C.top f) (hf : ∀ y, B.floor (ε y) = f (C.floor y))
  {β : ℝ → ℝ} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} {hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)} {k' : ∀ c, AlmostComplexStructure E2 (Y' c).S} {hk' : ∀ c, (𝔅'.𝒟 c).AgreesOn (k' c)}
  {x : (GSp δ hB N) 0} {x' : (GSp δ hC N) 0} {ℓ : ℝ}

include F hf in
/-- **An interface of `C` which is not glued is an interface of `B`** which is not glued. -/
theorem iface_of_zero (M : X.Match f (β := β) hk hk' x x' ℓ) (hh : h ≤ B.top) {z z' : (NodedSurface.sigma Y').S} (hz : C.IsIface z z') (h0 : (gluePar x').at' z = 0) :
    B.IsIface (ε z) (ε z') ∧ (gluePar x).at' (ε z) = 0 := by
  have hl := hC.floor_le z'
  have e0 := hz.2
  have hyt : C.floor z < C.top := by omega
  rw [gluePar_at_nodes M.dom' hz.1, gluingConst_eq_zero_iff] at h0
  have h1 : x'.1 (ifaceIdx hC ⟨(z, z'), hz⟩) = 0 := (glPar_iface_eq_zero_iff M.dom' ⟨(z, z'), hz⟩).1 h0
  have h2 : chainPar x.1 (f (C.floor z)) (f (C.floor z + 1)) = 0 := by rw [M.r] at h1; exact h1
  rcases F.step M.next hh hyt with h3 | ⟨h3, h4, h5⟩
  · exact absurd h2 ((KeptFloors.chainPar_ne_iff M.dom.2 M.dom.1.2.1).2 h3)
  · obtain ⟨S, hS⟩ := (X.drop.iface z z').1 hz
    have hi : B.IsIface (ε z) (ε z') := by
      cases hS with
      | base _ _ h _ => exact h
      | step hc _ hp h _ =>
        have b1 := (hc.floors hB).1
        have b2 := hp.floor_eq hB
        have b3 := h.2
        have b4 := hf z
        have b5 := hf z'
        rw [e0] at b5
        omega
    refine ⟨hi, ?_⟩
    rw [gluePar_at_nodes M.dom hi.1, gluingConst_eq_zero_iff]
    refine (glPar_iface_eq_zero_iff M.dom ⟨(ε z, ε z'), hi⟩).2 ?_
    rw [show ifaceIdx hB ⟨(ε z, ε z'), hi⟩ = ⟨f (C.floor z), h4⟩ from Fin.ext (hf z)]
    exact h5

variable (X) in
include X in
/-- **Every point of the glued surface can be joined to a point `[y₁]` with `ε(y₁) ∈ S°`**: a locally constant function which is known at these points is known everywhere. -/
theorem floor_eq_of_dom {g : (MultiDisks.glued 𝔅'.𝒟 (gluePar x') hk').S → ℕ} (hg : IsLocallyConstant g) {g' : (NodedSurface.sigma Y').S → ℕ} (hg' : IsLocallyConstant g')
    (hgg : ∀ y ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar x'), ε y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) → g (MultiDisks.proj 𝔅'.𝒟 (gluePar x') hk' y) = g' y)
    {y : (NodedSurface.sigma Y').S} (hy : y ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar x')) : g (MultiDisks.proj 𝔅'.𝒟 (gluePar x') hk' y) = g' y := by
  by_cases h1 : ε y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x)
  · exact hgg y hy h1
  rw [mem_dom_iff_chart (hB := hB)] at h1
  push Not at h1
  obtain ⟨z, hz, h0, w, hw, h2⟩ := h1
  have hw1 : ‖w‖ ≤ 1 := hw.trans (norm_at_lt _ _).le
  obtain ⟨z, h3, rfl, h4⟩ := X.exists_end hz hw1 h2
  -- the radius from `w` to the boundary of the disc
  obtain ⟨u, hu, hwu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ w = (‖w‖ : ℂ) * u := by
    by_cases hw0 : w = 0
    · exact ⟨1, norm_one, by rw [hw0]; simp⟩
    · refine ⟨w / ‖w‖, by rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw0)], ?_⟩
      rw [mul_div_cancel₀]; exact_mod_cast norm_ne_zero_iff.2 hw0
  have hsu : ∀ s ∈ Icc ‖w‖ 1, ‖(s : ℂ) * u‖ = s := fun s hs => by
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ((norm_nonneg _).trans hs.1)]
  let c : ℝ → (NodedSurface.sigma Y').S := fun s => (𝔅'.chart z).symm ((s : ℂ) * u)
  have hc : ContinuousOn c (Icc ‖w‖ 1) := by
    refine ContinuousOn.comp (g := (𝔅'.chart z).symm) (t := closedBall 0 1) ((𝔅'.chart z).continuousOn_symm.mono (𝔅'.isHolChart h3).2) (by fun_prop) fun s hs => ?_
    rw [mem_closedBall_zero_iff, hsu s hs]; exact hs.2
  have hd : ∀ s ∈ Icc ‖w‖ 1, c s ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar x') := fun s hs => (mem_dom_iff_chart (hB := hC)).2 fun z₁ hz₁ h5 w₁ h6 h7 => by
    obtain ⟨rfl, h8⟩ := eq_of_chart_symm_eq 𝔅' h3 (Or.inr hz₁) ((hsu s hs).le.trans hs.2) (h6.trans (norm_at_lt _ _).le) h7
    refine (mem_dom_iff_chart (hB := hC)).1 hy z hz₁ h5 w ?_ h4
    rw [← h8, hsu s hs] at h6
    exact hs.1.trans h6
  have he : ε (c 1) ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) := by
    have h5 : c 1 = (𝔅'.chart z).symm u := by simp only [c, Complex.ofReal_one, one_mul]
    rw [h5, X.disc z h3 u (mem_closedBall_zero_iff.2 hu.le)]
    refine (mem_dom_iff_chart (hB := hB)).2 fun z₁ hz₁ h5 w₁ h6 h7 => ?_
    obtain ⟨-, h8⟩ := eq_of_chart_symm_eq 𝔅 (Or.inr hz) (Or.inr hz₁) hu.le (h6.trans (norm_at_lt _ _).le) h7
    rw [← h8, hu] at h6
    exact absurd (norm_at_lt _ _) (not_lt.2 h6)
  have h1w : (1 : ℝ) ∈ Icc ‖w‖ 1 := ⟨hw1, le_rfl⟩
  have hww : ‖w‖ ∈ Icc ‖w‖ 1 := ⟨le_rfl, hw1⟩
  have hyc : y = c ‖w‖ := by rw [h4]; exact congrArg _ hwu
  have hpc : ContinuousOn (fun s => MultiDisks.proj 𝔅'.𝒟 (gluePar x') hk' (c s)) (Icc ‖w‖ 1) := fun s hs =>
    ContinuousAt.comp_continuousWithinAt (f := c) (g := MultiDisks.proj 𝔅'.𝒟 (gluePar x') hk') (MultiDisks.mdifferentiableAt_proj hk' (hd s hs)).continuousAt (hc s hs)
  have e1 := hg.apply_eq_of_isPreconnected (isPreconnected_Icc.image _ hpc) (mem_image_of_mem _ hww) (mem_image_of_mem _ h1w)
  have e2 := hg'.apply_eq_of_isPreconnected (isPreconnected_Icc.image _ hc) (mem_image_of_mem _ hww) (mem_image_of_mem _ h1w)
  rw [hyc]
  exact e1.trans ((hgg _ (hd 1 h1w) he).trans e2.symm)

/-- The shift of the floors which are glued to the floor `i`. -/
theorem exists_shift (F : KeptFloors (B.Kept W) l h C.top f) (hf : ∀ y, B.floor (ε y) = f (C.floor y)) (M : X.Match f (β := β) hk hk' x x' ℓ) (hh : h ≤ B.top) :
    ∃ c : ℕ → ℝ, ∀ y, gluedShift x.1 (flo hB (ε y)) - gluedShift x'.1 (flo hC y) = c (floorIndex x'.1 (C.floor y)) := by
  classical
  let d : (NodedSurface.sigma Y').S → ℝ := fun y => gluedShift x.1 (flo hB (ε y)) - gluedShift x'.1 (flo hC y)
  have key : ∀ y y', C.floor y ≤ C.floor y' → floorIndex x'.1 (C.floor y) = floorIndex x'.1 (C.floor y') → d y' = d y := fun y y' h1 h2 => by
    have h3 := F.gluedShift_eq M.next hh M.dom.2 M.dom.1.2.1 h1 (hC.floor_le y') (by rw [M.r] at h2; exact h2)
    have a1 : ∀ y, flo hB (ε y) = ⟨f (C.floor y), by have := (F.le_of (C.floor y) (hC.floor_le y)).2; omega⟩ := fun y => Fin.ext (hf y)
    simp only [d, a1, M.r]
    exact h3
  refine ⟨fun i => if h : ∃ y, floorIndex x'.1 (C.floor y) = i then d h.choose else 0, fun y => ?_⟩
  have h1 : ∃ y₁, floorIndex x'.1 (C.floor y₁) = floorIndex x'.1 (C.floor y) := ⟨y, rfl⟩
  simp only [dif_pos h1]
  rcases le_total (C.floor y) (C.floor h1.choose) with h2 | h2
  · exact (key _ _ h2 h1.choose_spec.symm).symm
  · exact key _ _ h2 h1.choose_spec

/-- **The piece of the glued building and the glued building without the trivial floors.** Let `x`, `x'` correspond to each other. Let the glued data over `x` be a building with values in `ℝ × Q`, in which the points over `W` are a part, and let the glued data over `x'` be a building. Then
the domains are isomorphic by `[y] ↦ [ε(y)]`, and the two buildings agree up to shifts of the floors off the parts `{s > ℓ}` at the punctures of `C`. -/
theorem exists_agreesAlong (F : KeptFloors (B.Kept W) l h C.top f) (hf : ∀ y, B.floor (ε y) = f (C.floor y)) (hL : L'.emb = L.emb) (M : X.Match f (β := β) hk hk' x x' ℓ) (hh : h ≤ B.top)
    (hb : (glueBuilding β 𝔅 L hk x).IsBuilding 3 (δ.δ 0).δ) (hv : ∀ q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), q ∉ B.punct → (glueAt β 𝔅 L hk x q).2 ∈ range L.emb)
    (hp : (glueBuilding β 𝔅 L hk x).IsPart (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' (W ∩ MultiDisks.dom 𝔅.𝒟 (gluePar x))) (floorIndex x.1 l) (floorIndex x.1 h))
    (hb' : (glueBuilding β 𝔅' L' hk' x').IsBuilding 3 (δ.δ 0).δ) :
    ∃ e : (MultiDisks.glued 𝔅'.𝒟 (gluePar x') hk').Iso ((MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).clopen hp.clopen),
      AgreesAlong e (glueBuilding β 𝔅' L' hk' x') ((glueBuilding β 𝔅 L hk x).restrict hp.clopen (floorIndex x.1 l) (floorIndex x.1 h)) (hiddenPart 𝔅' hk' x' ℓ) ∧
      ∀ y ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar x'), ε y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) →
        (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).incl hp.clopen (e.φ (MultiDisks.proj 𝔅'.𝒟 (gluePar x') hk' y)) = MultiDisks.proj 𝔅.𝒟 (gluePar x) hk (ε y) := by
  obtain ⟨Φ, h1, h2, h3, h4, h5, h6, h7⟩ := DropGluing.exists_emb_ends hB M.glue hC hk hk'
  set G := glueBuilding β 𝔅 L hk x with hGdef
  set G' := glueBuilding β 𝔅' L' hk' x' with hG'def
  have hs := isShape_withAngles 𝔅 x.2.2
  have hs' := isShape_withAngles 𝔅' x'.2.2
  have ha := admissible_withAngles (𝔅 := 𝔅) M.dom
  have ha' := admissible_withAngles (𝔅 := 𝔅') M.dom'
  have hWc := X.isRange.clopen
  let P : Building H 3 (δ.δ 0).δ := (⟨_, G, hb⟩ : Building H 3 (δ.δ 0).δ).restrict le_rfl (δ.δ 0).pos hp
  let α' : Building H 3 (δ.δ 0).δ := ⟨_, G', hb'⟩
  let ι : P.dom.S → (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S := (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).incl hp.clopen
  have hag : Agree ι P.data G (floorIndex x.1 l) := hp.agree
  have hri : range ι = range Φ := ((MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).range_incl hp.clopen).trans h2.symm
  -- the isomorphism of the domains
  choose σ hσ using fun ζ => (hri.symm.subset (mem_range_self ζ) : Φ ζ ∈ range ι)
  have hσe : NodedSurface.IsEmb (X := P.dom) (Y := α'.dom) σ := hag.emb.factor h1 hσ
  let e : α'.dom.Iso P.dom := hσe.iso (fun y => by
    obtain ⟨ζ, hζ⟩ := hri.subset (mem_range_self y)
    exact ⟨ζ, hag.emb.injective ((hσ ζ).trans hζ)⟩) fun ζ ζ' => by rw [← hag.nodes, hσ, hσ]; exact h3 ζ ζ'
  have he : ∀ ζ, ι (e.φ ζ) = Φ ζ := hσ
  have hD : ∀ ζ v, tm (MultiDisks.glued 𝔅'.𝒟 (gluePar x') hk') (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk) Φ ζ v = e.D ζ v := fun ζ v => by
    have a1 := hag.emb.tm_comp (NodedSurface.isEmb_iso e) ζ v
    rw [show (fun z => ι (e.φ z)) = Φ from funext he] at a1
    refine a1.trans ?_
    rw [show tm P.dom (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk) ι (e.φ ζ) = ContinuousLinearMap.id ℝ E2 from NodedSurface.tm_incl _ hp.clopen _]
    rfl
  -- the punctures
  have hpos : ∀ ζ, e.φ ζ ∈ P.data.posAll ↔ ζ ∈ G'.posAll := fun ζ => by
    rw [← hag.pos, he, show G.posAll = _ from hs.glue_posAll hk ha (𝔅.free_subset_core _), show G'.posAll = _ from hs'.glue_posAll hk' ha' (𝔅'.free_subset_core _)]
    exact h5 ζ
  have hneg : ∀ ζ, e.φ ζ ∈ P.data.negAll ↔ ζ ∈ G'.negAll := fun ζ => by
    rw [← hag.neg, he, show G.negAll = _ from hs.glue_negAll hk ha (𝔅.free_subset_core _), show G'.negAll = _ from hs'.glue_negAll hk' ha' (𝔅'.free_subset_core _)]
    exact h6 ζ
  -- the floors
  have hflG : ∀ y ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar x'), G'.floor (MultiDisks.proj 𝔅'.𝒟 (gluePar x') hk' y) = floorIndex x'.1 (C.floor y) := fun y hy => glueBuilding_floor hk' M.dom' hy
  have hfl : ∀ ζ, P.data.floor (e.φ ζ) = G'.floor ζ := fun ζ => by
    obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk' ζ
    rw [hflG y hy]
    refine X.floor_eq_of_dom (x := x) (hk' := hk') (g := fun ζ => P.data.floor (e.φ ζ)) (P.isBuilding.floor_const.comp_continuous e.φ.continuous) (g' := fun y => floorIndex x'.1 (C.floor y)) (hC.floor_const.comp (floorIndex x'.1)) (fun y hy hyd => ?_) hy
    have a1 := hag.floor (e.φ (MultiDisks.proj 𝔅'.𝒟 (gluePar x') hk' y))
    rw [he, h4 y hy hyd] at a1
    have a2 : G.floor (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk (ε y)) = floorIndex x.1 (B.floor (ε y)) := glueBuilding_floor hk M.dom hyd
    have a3 := F.floorIndex_eq M.next hh M.dom.2 M.dom.1.2.1 (hC.floor_le y)
    rw [a2, hf y, a3] at a1
    have a4 : floorIndex x'.1 (C.floor y) = floorIndex (fun i : Fin C.top => chainPar x.1 (f i) (f (i + 1))) (C.floor y) := by rw [M.r]
    simp only [a4]
    omega
  have hif : ∀ ζ ζ', P.data.IsIface (e.φ ζ) (e.φ ζ') ↔ G'.IsIface ζ ζ' := fun ζ ζ' => by
    rw [IsIface, IsIface, hfl, hfl]
    exact and_congr_left fun _ => e.mem_nodes_iff ζ ζ'
  have hpu : ∀ ζ, e.φ ζ ∈ P.data.punct ↔ ζ ∈ G'.punct := fun ζ => or_congr (hpos ζ) (hneg ζ)
  -- a point over `W`
  have hin : ∀ ζ p, p ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) → MultiDisks.proj 𝔅.𝒟 (gluePar x) hk p = Φ ζ → p ∈ W := fun ζ p hpd h => by
    obtain ⟨w, ⟨hw, hw'⟩, h8⟩ : Φ ζ ∈ MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' (W ∩ MultiDisks.dom 𝔅.𝒟 (gluePar x)) := h2 ▸ mem_range_self ζ
    exact mem_of_proj_eq hB hk M.glue.gluePart hw' hpd (h8.trans h.symm) hw
  have hdisc : ∀ ζ, ζ ∉ G'.punct → ζ ∉ hiddenPart 𝔅' hk' x' ℓ → ∃ y ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar x'), MultiDisks.proj 𝔅'.𝒟 (gluePar x') hk' y = ζ ∧ y ∉ C.punct ∧ y ∉ discPart 𝔅'.chart C.punct ℓ := fun ζ hζ hζ' => by
    simp only [hiddenPart, mem_ofPred_eq] at hζ'
    push Not at hζ'
    obtain ⟨y, a1, a2, a3⟩ := hζ'
    refine ⟨y, a1, a2, fun a4 => hζ ?_, a3⟩
    rw [show G'.punct = _ from glueBuilding_punct hk' M.dom']
    exact ⟨y, ⟨a4, a1⟩, a2⟩
  obtain ⟨c, hc⟩ := exists_shift F hf M hh
  refine ⟨e, ⟨fun ζ => ?_, fun ζ => ?_, fun ζ => ?_, hfl, fun ζ => ?_, fun ζ ζ' => ?_, fun ζ hζ hζ' => ?_, c, fun ζ hζ hζ' => ?_⟩, fun y hy hyd => (he _).trans (h4 y hy hyd)⟩
  · refine (P.mem_neg_iff _).trans (Iff.trans ?_ (α'.mem_neg_iff ζ).symm)
    refine and_congr (hneg ζ) ⟨fun h z hz => h _ ((hif z ζ).2 hz), fun h z hz => ?_⟩
    obtain ⟨z, rfl⟩ := e.surjective z
    exact h z ((hif z ζ).1 hz)
  · refine (hag.mark _).symm.trans ((iff_of_eq (congrArg (· ∈ G.mark) (he ζ))).trans ?_)
    constructor
    · rintro ⟨p, hpm, h8⟩
      have b1 := MultiDisks.core_subset_dom (𝔅.free_subset_core (gluePar x) (Or.inl (Or.inr hpm)))
      have b2 := hin ζ p b1 h8
      obtain ⟨m, rfl⟩ := X.drop.range.superset (show p ∈ _ from ⟨b2, X.isRange.floor_le p b2, p, b2, rfl, hB.not_isTrivialCyl_of_mark hpm⟩)
      have b3 := (X.drop.mark m).1 hpm
      have b4 := MultiDisks.core_subset_dom (𝔅'.free_subset_core (gluePar x') (Or.inl (Or.inr b3)))
      exact ⟨m, b3, h1.injective ((h4 m b4 b1).trans h8)⟩
    · rintro ⟨m, hm, rfl⟩
      have b1 := (X.drop.mark m).2 hm
      have b3 := MultiDisks.core_subset_dom (𝔅.free_subset_core (gluePar x) (Or.inl (Or.inr b1)))
      have b4 := MultiDisks.core_subset_dom (𝔅'.free_subset_core (gluePar x') (Or.inl (Or.inr hm)))
      exact ⟨ε m, b1, (h4 m b4 b3).symm⟩
  · refine (P.mem_pos_iff _).trans (Iff.trans ?_ (α'.mem_pos_iff ζ).symm)
    refine and_congr (hpos ζ) ⟨fun h z hz => h _ ((hif ζ z).2 hz), fun h z hz => ?_⟩
    obtain ⟨z, rfl⟩ := e.surjective z
    exact h z ((hif ζ z).1 hz)
  · by_cases hζ : ζ ∈ G'.punct
    · obtain ⟨y, ⟨b1, b2⟩, rfl⟩ : ζ ∈ MultiDisks.proj 𝔅'.𝒟 (gluePar x') hk' '' (C.punct ∩ MultiDisks.dom 𝔅'.𝒟 (gluePar x')) := (show G'.punct = _ from glueBuilding_punct hk' M.dom') ▸ hζ
      obtain ⟨p, b3, b4, b5, b6, b7⟩ := h7 y b1 b2
      refine (hag.orbit _).trans ((congrArg G.orbit ((he _).trans b7)).trans ?_)
      exact (hs.glue_orbit hk (𝔅.free_subset_core _) b3).trans (b6.trans (hs'.glue_orbit hk' (𝔅'.free_subset_core _) b2).symm)
    · rw [(hb'.orbit_none ζ).2 hζ]
      exact (P.isBuilding.orbit_none _).2 fun h => hζ ((hpu ζ).1 h)
  · -- the angles
    change G.angle (ι (e.φ ζ)) (ι (e.φ ζ')) = _
    rw [he, he]
    have hTm : ∀ z ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar x'), ε z ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) → ∀ v,
        e.D (MultiDisks.proj 𝔅'.𝒟 (gluePar x') hk' z) (MultiDisks.D 𝔅'.𝒟 (gluePar x') hk' z v) = MultiDisks.D 𝔅.𝒟 (gluePar x) hk (ε z) (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) ε z v) := fun z hz hzd v => by
      rw [← hD]
      have b0 : (Φ ∘ MultiDisks.proj 𝔅'.𝒟 (gluePar x') hk') =ᶠ[𝓝 z] fun z => MultiDisks.proj 𝔅.𝒟 (gluePar x) hk (ε z) := by
        filter_upwards [MultiDisks.isOpen_dom.mem_nhds hz, (MultiDisks.isOpen_dom.preimage X.drop.emb.emb.continuous).mem_nhds hzd] with z' b1 b2 using h4 z' b1 b2
      have b1 := MultiDisks.mfderiv_comp_proj hk' hz ((h1.smooth (MultiDisks.proj 𝔅'.𝒟 (gluePar x') hk' z)).mdifferentiableAt (by simp)) v
      refine b1.symm.trans ?_
      have b2 := b0.mfderiv_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2))
      have b3 := mfderiv_comp z (MultiDisks.mdifferentiableAt_proj hk hzd) (X.drop.emb.mdiff z)
      exact congrArg (fun T : E2 →L[ℝ] E2 => T v) (b2.trans b3)
    ext w
    constructor
    · rintro ⟨p, p', b1, b2, b3, b4, v, b5, rfl⟩
      obtain ⟨c1, c2⟩ := mem_core_of_nodes (𝒟 := 𝔅.𝒟) b1.1 b2
      -- the pair comes from `C`
      have b6 : G.IsIface (Φ ζ) (Φ ζ') := (hs.glue_isIface hk ha (a' := G.a) (u' := G.u)).2 ⟨p, p', b1, b2, b3, b4⟩
      have b7 : G'.IsIface ζ ζ' := by rw [← hif, ← hag.isIface_iff, he, he]; exact b6
      obtain ⟨z, z', d1, d2, rfl, rfl⟩ := (hs'.glue_isIface hk' ha' (a' := G'.a) (u' := G'.u)).1 b7
      obtain ⟨d3, d4⟩ := iface_of_zero F hf M hh d1 d2
      obtain ⟨d5, d6⟩ := mem_core_of_nodes (𝒟 := 𝔅'.𝒟) d1.1 d2
      obtain ⟨d7, d8⟩ := mem_core_of_nodes (𝒟 := 𝔅.𝒟) d3.1 d4
      have d5 := MultiDisks.core_subset_dom d5
      have d6 := MultiDisks.core_subset_dom d6
      have d7 := MultiDisks.core_subset_dom d7
      have d8 := MultiDisks.core_subset_dom d8
      obtain rfl := MultiDisks.eq_of_proj_eq hk c1 d7 (b3.trans (h4 z d5 d7))
      obtain rfl := MultiDisks.eq_of_proj_eq hk c2 d8 (b4.trans (h4 z' d6 d8))
      obtain ⟨v₁, hv₁⟩ := X.drop.emb.tm_surjective z v.1
      obtain ⟨v₂, hv₂⟩ := X.drop.emb.tm_surjective z' v.2
      refine ⟨(MultiDisks.D 𝔅'.𝒟 (gluePar x') hk' z v₁, MultiDisks.D 𝔅'.𝒟 (gluePar x') hk' z' v₂), ⟨z, z', d1, d2, rfl, rfl, (v₁, v₂), ?_, rfl⟩, ?_⟩
      · change (v₁, v₂) ∈ angleOf δ 𝔅' hC x'.2.2 z z'
        rw [M.angle ⟨(z, z'), d1⟩ d3]
        have b8 : (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) ε z v₁, tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) ε z' v₂) = v := Prod.ext hv₁ hv₂
        have b9 : v ∈ angleOf δ 𝔅 hB x.2.2 (ε z) (ε z') := b5
        rw [← b8] at b9
        exact b9
      · refine Prod.ext ((hTm z d5 d7 v₁).trans ?_) ((hTm z' d6 d8 v₂).trans ?_)
        · rw [hv₁]; rfl
        · rw [hv₂]; rfl
    · rintro ⟨_, ⟨z, z', d1, d2, rfl, rfl, v, d9, rfl⟩, rfl⟩
      obtain ⟨d3, d4⟩ := iface_of_zero F hf M hh d1 d2
      obtain ⟨d5, d6⟩ := mem_core_of_nodes (𝒟 := 𝔅'.𝒟) d1.1 d2
      obtain ⟨d7, d8⟩ := mem_core_of_nodes (𝒟 := 𝔅.𝒟) d3.1 d4
      have d5 := MultiDisks.core_subset_dom d5
      have d6 := MultiDisks.core_subset_dom d6
      have d7 := MultiDisks.core_subset_dom d7
      have d8 := MultiDisks.core_subset_dom d8
      have d10 : v ∈ angleOf δ 𝔅' hC x'.2.2 z z' := d9
      rw [M.angle ⟨(z, z'), d1⟩ d3] at d10
      exact ⟨ε z, ε z', d3, d4, (h4 z d5 d7).symm, (h4 z' d6 d8).symm, _, d10, Prod.ext (hTm z d5 d7 v.1).symm (hTm z' d6 d8 v.2).symm⟩
  · obtain ⟨y, b1, rfl, b2, b3⟩ := hdisc ζ hζ hζ'
    have b4 := M.mem y b1 b3
    refine (hag.u _).trans ((congrArg G.u ((he _).trans (h4 y b1 b4))).trans ?_)
    obtain ⟨q, hq⟩ := hv (ε y) b4 fun h => b2 ((X.isRestr.punct y).1 h)
    have b5 : glueQ β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk (ε y)) = q := glueQ_eq hk hq.symm
    have b6 : glueQ β 𝔅' L' hk' x' (MultiDisks.proj 𝔅'.𝒟 (gluePar x') hk' y) = q := glueQ_eq hk' (by
      rw [hL, hq]; exact (M.val y b1 b2 b3).1.symm)
    exact b5.trans b6.symm
  · obtain ⟨y, b1, rfl, b2, b3⟩ := hdisc ζ hζ hζ'
    have b4 := M.mem y b1 b3
    refine (hag.a _).trans ((congrArg G.a ((he _).trans (h4 y b1 b4))).trans ?_)
    rw [hflG y b1, ← hc y]
    exact (M.val y b1 b2 b3).2

end RemovalData

end SFT
