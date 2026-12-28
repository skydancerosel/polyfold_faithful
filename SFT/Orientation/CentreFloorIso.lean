import SFT.Orientation.ChartLetters
import SFT.Orientation.CentreEmbedding
import SFT.Orientation.CentreZ
import SFT.Orientation.CentreGlue
import SFT.Orientation.LimitDeco
import SFT.Invariance.JoinFloors

/-!
# The curves of a floor in the chart of the joined building and in a chart of the floor

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let the building at the centre of a chart `X` be isomorphic by `g` to a building `β`, let `f` be an isomorphism of a joined building with `β`, and let `f_v` be an isomorphism of the lower building `v` with the building at the centre of a chart of `v`. The curves of the lowest floor of `X` are then isomorphic to the surface of the chart of `v`, by one
isomorphism `e` which is given by `g`, `f` and `f_v`. It respects the punctures with their weights, the maps up to a shift, the orders and the markers. The same holds for `u` and the upper floor.

* `IsPartOf`: a surface with an end system which is a part of a building; `isPartOf_curves`: the curves of a part of the building at the centre of a chart.
* **`IsPartOf.exists_iso`**: the isomorphism `τ` with `f (ι (τ z)) = g (κ z)`; `IsPartOf.compatOn`, `IsPartOf.exists_shift`, `IsPartOf.map_u`, `IsPartOf.ray`: its properties.
* `range_curves`, `exists_iso_curves`: the curves of a part are the points on the floor which are not on trivial cylinders.
* `CentreSetup.exists_iso_deco`: an isomorphism with the building of the chart of `S`, with the condition that it carries a decoration to the one of `S`; **`CentreSetup.or_eq_limDeco`**: the orientation of `S` is the one of `limDeco`.
* **`CentreSetup.HasCurveIso`**: the isomorphism of the curves with the surface of the chart of `S`, with all its properties; **`CentreSetup.hasCurveIso_low`**, **`CentreSetup.hasCurveIso_upp`**: it exists for the two floors of a joined building.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface Building EndSystem ChartData Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Parts of a building -/

/-- **The surface `X₀` with the end system `W₀` is a part of the building `α`**, by the inclusion `κ`. -/
structure IsPartOf {X₀ : NodedSurface} (W₀ : EndSystem X₀) (α : Building H 3 (δ.δ 0).δ) (κ : X₀.S → α.dom.S) : Prop where
  emb : NodedSurface.IsEmb (X := α.dom) (Y := X₀) κ
  tm : ∀ y t, tm X₀ α.dom κ y t = t
  nodes : ∀ y y', s(κ y, κ y') ∈ α.dom.nodes ↔ s(y, y') ∈ X₀.nodes
  Γ : ∀ y, y ∈ W₀.Γ ↔ κ y ∈ α.data.punct
  D : ∀ y y', s(y, y') ∈ W₀.D ↔ s(κ y, κ y') ∈ (α.ends δ).D
  w : ∀ m y, W₀.w m y = (δ.δ m).δ (α.data.orbit (κ y))

theorem tm_pval {X : NodedSurface} {U : TopologicalSpace.Opens X.S} {hU : IsClosed (U : Set X.S)} (y : (X.part U hU).S) (t : E2) : tm (X.part U hU) X (pval hU) y t = t :=
  congrArg (fun L : E2 →L[ℝ] E2 => L t) (hasMFDerivAt_pval y).mfderiv

/-- **The curves of a part of the building at the centre of a chart**: the components of the lowest floor (`i = false`), respectively of the floors above it, which are not trivial cylinders. -/
theorem isPartOf_curves (X : ChartData δ) (i : Bool) : IsPartOf (J := J) ((X.partLev i).cylPart.sys true) X.centreBuilding (fun z => X.floorPart.val i ((X.partLev i).cylPart.val true z)) where
  emb := (isEmb_pval _ (X.floorPart.closed i)).comp (isEmb_pval _ ((X.partLev i).cylPart.closed true))
  tm y t := by
    refine ((isEmb_pval _ (X.floorPart.closed i)).tm_comp (isEmb_pval _ ((X.partLev i).cylPart.closed true)) y t).trans ?_
    exact (tm_pval _ _).trans (tm_pval _ _)
  nodes y y' := Iff.rfl
  Γ y := Iff.rfl
  D y y' := Iff.rfl
  w m y := rfl

namespace IsPartOf

variable {X₀ : NodedSurface} {W₀ : EndSystem X₀} {α β γ v w : Building H 3 (δ.δ 0).δ} {κ : X₀.S → α.dom.S} (hκ : IsPartOf W₀ α κ) {ι : v.dom.S → γ.dom.S} {s : ℕ} (hι : BuildingData.Agree ι v.data γ.data s) (ht : ∀ y t, SFT.tm v.dom γ.dom ι y t = t)
  (g : Iso α β) (f : Iso γ β)

include hκ hι in
/-- **The isomorphism `τ` of the part with `v`**, if `g` and `f` have the same image on the part and on `v`. -/
theorem exists_iso (hr : range (fun z => g.φ.φ (κ z)) = range fun y => f.φ.φ (ι y)) : ∃ τ : X₀.Iso v.dom, ∀ z, f.φ.φ (ι (τ.φ z)) = g.φ.φ (κ z) := by
  have h1 : ∀ z, ∃ y, f.φ.φ (ι y) = g.φ.φ (κ z) := fun z => hr.subset ⟨z, rfl⟩
  choose σ hσ using h1
  have hf := (isEmb_iso f.φ).comp hι.emb
  have hg := (isEmb_iso g.φ).comp hκ.emb
  have hσe : NodedSurface.IsEmb (X := v.dom) (Y := X₀) σ := hf.factor hg hσ
  refine ⟨hσe.iso (fun y => ?_) fun z z' => ?_, hσ⟩
  · obtain ⟨z, hz⟩ := hr.superset ⟨y, rfl⟩
    exact ⟨z, hf.injective ((hσ z).trans hz)⟩
  · rw [← hι.nodes, ← f.φ.mem_nodes_iff, hσ, hσ, g.φ.mem_nodes_iff, hκ.nodes]

variable {g f} {τ : X₀.Iso v.dom} (hτ : ∀ z, f.φ.φ (ι (τ.φ z)) = g.φ.φ (κ z)) (fv : Iso v w)

include hκ hι hτ

theorem punct_iff (z : X₀.S) : z ∈ W₀.Γ ↔ τ.φ z ∈ v.data.punct := by
  rw [hκ.Γ, ← hι.punct]
  have h1 := (compatOn_building g).Γ (κ z)
  have h2 := (compatOn_building f).Γ (ι (τ.φ z))
  rw [hτ] at h2
  exact h1.trans h2.symm

theorem orbit (z : X₀.S) : v.data.orbit (τ.φ z) = α.data.orbit (κ z) := by
  rw [hι.orbit, ← f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt, hτ, g.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt]

/-- **The punctures, the nodal pairs and the weights** correspond to each other. -/
theorem compatOn : CompatOn (τ.trans fv.φ) W₀ (w.ends δ) := by
  have h0 : CompatOn τ W₀ (v.ends δ) := by
    refine ⟨hκ.punct_iff hι hτ, fun x y => ?_, fun m x _ => ?_⟩
    · rw [hκ.D]
      have h1 := (compatOn_building g).D (κ x) (κ y)
      have h2 := (compatOn_building f).D (ι (τ.φ x)) (ι (τ.φ y))
      rw [hτ, hτ] at h2
      refine (h1.trans h2.symm).trans (and_congr (hι.nodes _ _) ?_)
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      exact and_congr (not_congr (hι.punct _)) (not_congr (hι.punct _))
    · rw [hκ.w]; exact congrArg _ (hκ.orbit hι hτ x).symm
  have h3 := compatOn_building fv
  exact ⟨fun x => (h0.Γ x).trans (h3.Γ _), fun x y => (h0.D x y).trans (h3.D _ _), fun m x hx => (h0.w m x hx).trans (h3.w m _ ((h0.pts x).1 hx))⟩

/-- **The map to `Q`.** -/
theorem map_u {z : X₀.S} (hz : z ∉ W₀.pts) : α.data.u (κ z) = w.data.u ((τ.trans fv.φ).φ z) := by
  have h1 : z ∉ W₀.Γ := fun h => hz (Or.inl h)
  have h2 : κ z ∉ α.data.punct := fun h => h1 ((hκ.Γ z).2 h)
  have h3 : τ.φ z ∉ v.data.punct := fun h => h1 ((hκ.punct_iff hι hτ z).2 h)
  have h4 : ι (τ.φ z) ∉ γ.data.punct := fun h => h3 ((hι.punct _).1 h)
  refine (g.comm_u _ h2).symm.trans ((congrArg β.data.u (hτ z)).symm.trans ((f.comm_u _ h4).trans ((hι.u _).symm.trans (fv.comm_u _ h3).symm)))

/-- **The map to `ℝ`**, up to one shift. -/
theorem exists_shift (hv : v.data.top = 0) : ∃ r : ℝ, ∀ z ∉ W₀.pts, α.data.a (κ z) = w.data.a ((τ.trans fv.φ).φ z) + r := by
  obtain ⟨c, hc⟩ := g.comm_a
  obtain ⟨c', hc'⟩ := f.comm_a
  obtain ⟨c'', hc''⟩ := fv.comm_a
  refine ⟨c' s - c s - c'' 0, fun z hz => ?_⟩
  have h1 : z ∉ W₀.Γ := fun h => hz (Or.inl h)
  have h2 : κ z ∉ α.data.punct := fun h => h1 ((hκ.Γ z).2 h)
  have h3 : τ.φ z ∉ v.data.punct := fun h => h1 ((hκ.punct_iff hι hτ z).2 h)
  have h4 : ι (τ.φ z) ∉ γ.data.punct := fun h => h3 ((hι.punct _).1 h)
  have h5 : v.data.floor (τ.φ z) = 0 := Nat.le_zero.1 ((v.isBuilding.floor_le _).trans hv.le)
  have h6 : γ.data.floor (ι (τ.φ z)) = s := by rw [hι.floor, h5, zero_add]
  have h7 : α.data.floor (κ z) = s := by rw [← g.floor, ← hτ, f.floor, h6]
  have e1 := hc _ h2
  have e2 := hc' _ h4
  have e3 := hc'' _ h3
  rw [h7, ← hτ] at e1
  rw [h6, ← hι.a] at e2
  rw [h5] at e3
  change _ = w.data.a (fv.φ.φ (τ.φ z)) + _
  linarith

include ht in
/-- The differentials of `g` and `f`. -/
theorem D_eq (z : X₀.S) (t : E2) : g.φ.D (κ z) t = f.φ.D (ι (τ.φ z)) (τ.D z t) := by
  have h1 := (isEmb_iso g.φ).tm_comp hκ.emb z t
  rw [hκ.tm] at h1
  have h2 := ((isEmb_iso f.φ).comp hι.emb).tm_comp (isEmb_iso τ) z t
  rw [(isEmb_iso f.φ).tm_comp hι.emb, ht] at h2
  refine h1.symm.trans (Eq.trans ?_ h2)
  exact congrArg (fun φ : X₀.S → β.dom.S => SFT.tm X₀ β.dom φ z t) (funext fun z => (hτ z).symm)

include ht in
/-- **The markers.** `ρ_α`, `ρ_β`, `ρ_v`, `ρ_w` are rays at the points; `ρ_β` is the image of `ρ_α` under `g` and of `ρ_v` under `f ∘ ι`, and `ρ_w` is the image of `ρ_v` under `f_v`, up to positive factors. Then `ρ_w` is the image of `ρ_α`. -/
theorem ray {ρα : α.dom.S → E2} {ρβ : β.dom.S → E2} {ρv : v.dom.S → E2} {ρw : w.dom.S → E2} (h1 : ∀ x ∈ α.data.punct, ∃ r : ℝ, 0 < r ∧ ρβ (g.φ.φ x) = r • g.φ.D x (ρα x)) (h2 : ∀ y, ρβ (f.φ.φ (ι y)) = f.φ.D (ι y) (ρv y))
    (h3 : ∀ y ∈ v.data.punct, ∃ r : ℝ, 0 < r ∧ ρw (fv.φ.φ y) = r • fv.φ.D y (ρv y)) {z : X₀.S} (hz : z ∈ W₀.Γ) : ∃ r : ℝ, 0 < r ∧ ρw ((τ.trans fv.φ).φ z) = r • (τ.trans fv.φ).D z (ρα (κ z)) := by
  obtain ⟨r, hr, e1⟩ := h1 _ ((hκ.Γ z).1 hz)
  obtain ⟨r', hr', e2⟩ := h3 _ ((hκ.punct_iff hι hτ z).1 hz)
  have e3 : ρv (τ.φ z) = r • τ.D z (ρα (κ z)) := by
    refine f.φ.D_injective (ι (τ.φ z)) ?_
    rw [← h2, hτ, e1, hκ.D_eq hι ht hτ, map_smul]
  refine ⟨r' * r, mul_pos hr' hr, ?_⟩
  refine e2.trans ?_
  rw [e3, map_smul, smul_smul, NodedSurface.Iso.D_trans]
  rfl

end IsPartOf

/-! ## 2. The curves of a floor of a joined building -/

/-- The curves of the part `i` are the points on the floor which are not on trivial cylinders. -/
theorem range_curves (X : ChartData δ) (ht : X.B.top = 1) {β : Building H 3 (δ.δ 0).δ} (g : Iso X.centreBuilding β) (i : Bool) :
    range (fun z => g.φ.φ (X.floorPart.val i ((X.partLev i).cylPart.val true z))) = β.floorPart (cond i 1 0) := by
  have key : ∀ x : X.Srf.S, x ∈ X.floorPart.U i ↔ X.B.floor x = cond i 1 0 := fun x => by
    cases i
    · exact (X.mem_floorPart_iff ht x).2
    · exact (X.mem_floorPart_iff ht x).1
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨(g.floor _).trans ((key _).1 (pval_mem _)), fun h => ?_⟩
    exact (X.partLev i).mem_cylPart_true.1 (pval_mem z) ((isTrivialCyl_iso g _).1 h)
  · rintro ⟨h1, h2⟩
    obtain ⟨x, rfl⟩ := g.φ.φ.surjective y
    obtain ⟨z, rfl⟩ := exists_pval (hU := X.floorPart.closed i) ((key x).2 ((g.floor x).symm.trans h1))
    obtain ⟨w, rfl⟩ := exists_pval (hU := (X.partLev i).cylPart.closed true) ((X.partLev i).mem_cylPart_true.2 fun h => h2 ((isTrivialCyl_iso g _).2 h))
    exact ⟨w, rfl⟩

/-- **The curves of the part `i` are isomorphic to `v`**, if `ι` is the inclusion of `v` as the floor `s` of a building `γ`. -/
theorem exists_iso_curves (X : ChartData δ) (ht : X.B.top = 1) (i : Bool) {v γ β : Building H 3 (δ.δ 0).δ} {ι : v.dom.S → γ.dom.S} (hι : BuildingData.Agree ι v.data γ.data (cond i 1 0)) (hr : range ι = γ.floorPart (cond i 1 0)) (g : Iso X.centreBuilding β) (f : Iso γ β) :
    ∃ τ : ((X.partLev i).cylPart.surf true).Iso v.dom, ∀ z, f.φ.φ (ι (τ.φ z)) = g.φ.φ (X.floorPart.val i ((X.partLev i).cylPart.val true z)) := by
  refine (isPartOf_curves X i).exists_iso hι g f ((range_curves X ht g i).trans ?_)
  rw [show (fun y => f.φ.φ (ι y)) = f.φ.φ ∘ ι from rfl, range_comp, hr]
  ext y
  obtain ⟨x, rfl⟩ := f.φ.φ.surjective y
  refine Iff.trans ?_ (f.φ.injective.mem_set_image).symm
  exact and_congr (by rw [← f.floor x]; rfl) (not_congr (isTrivialCyl_iso f x))

/-! ## 3. The orders and the markers -/

section Marked

variable {X₀ : NodedSurface} {W₀ : EndSystem X₀} {Y : NodedSurface} {W' : EndSystem Y} {e : X₀.Iso Y} (hc : CompatOn e W₀ W') {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : SFT.Fredholm.Ambient J Φ)
  {a : X₀.S → ℝ} {u : X₀.S → Q} {a' : Y.S → ℝ} {u' : Y.S → Q} {c : X₀.S → ℝ} (hl : IsLocallyConstant c) (ha : ∀ y ∉ W₀.pts, a y = a' (e.φ y) + c y) (hu : ∀ y ∉ W₀.pts, u y = u' (e.φ y))
  (h : W₀.IsSmoothCylMap J.Jtilde a u) (h' : W'.IsSmoothCylMap J.Jtilde a' u')

/-- **Coordinates with corresponding markers** have the same markers. -/
theorem angle_of_marked {𝒪 : OrbitData W₀ J a u} {𝒪' : OrbitData W' J a' u'} {ray : X₀.S → E2} {ray' : Y.S → E2} (hm : 𝒪.Marked ray) (hm' : 𝒪'.Marked ray') (h1 : ∀ y ∈ W₀.Γ, ∃ s : ℝ, 0 < s ∧ ray' (e.φ y) = s • e.D y (ray y)) (x : W₀.Γ) :
    Angle (𝒪.φ x) (e.chart (𝒪'.φ ((along_map hc 𝒜 hl ha hu h h').pt x))) 0 := by
  have h2 : (𝒪'.pull hc 𝒜 hl ha hu h h').Marked ray := fun x => by
    obtain ⟨s, hs, e1⟩ := h1 x.1 x.2
    obtain ⟨t, ht, e2⟩ := hm' ((along_map hc 𝒜 hl ha hu h h').pt x)
    refine ⟨s⁻¹ * t, mul_pos (inv_pos.2 hs) ht, ?_⟩
    refine (NodedSurface.Iso.dφ_chart e (𝒪'.end_ ((along_map hc 𝒜 hl ha hu h h').pt x)).end_.hol (ray x.1)).trans ?_
    rw [show ((along_map hc 𝒜 hl ha hu h h').pt x).1 = e.φ x.1 from rfl, e1, map_smul] at e2
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    rw [Complex.ofReal_mul, Complex.ofReal_inv, ← e2, Complex.real_smul, inv_mul_cancel_left₀ hs0]
  exact hm.angle h2 x

include hc in
/-- **An order of the punctures**, carried to the other surface. -/
theorem exists_order {l : List W'.Γ} (h1 : l.Nodup) (h2 : ∀ x, x ∈ l) : ∃ l₀ : List W₀.Γ, l₀.Nodup ∧ (∀ x, x ∈ l₀) ∧ l.map (fun x => x.1) = l₀.map fun x => e.φ x.1 := by
  have h3 : ∀ x : W'.Γ, e.φ.symm x.1 ∈ W₀.Γ := fun x => (hc.Γ _).2 (by rw [e.φ.apply_symm_apply]; exact x.2)
  refine ⟨l.map fun x => ⟨e.φ.symm x.1, h3 x⟩, h1.map fun x y h => Subtype.ext (e.φ.symm.injective (congrArg Subtype.val h)), fun x => ?_, ?_⟩
  · exact List.mem_map.2 ⟨⟨e.φ x.1, (hc.Γ _).1 x.2⟩, h2 _, Subtype.ext (e.φ.symm_apply_apply _)⟩
  · rw [List.map_map]
    exact List.map_congr_left fun x _ => (e.φ.apply_symm_apply x.1).symm

theorem order_eq {l : List W'.Γ} {l₀ : List W₀.Γ} (h1 : l.map (fun x => x.1) = l₀.map fun x => e.φ x.1) : l = l₀.map (along_map hc 𝒜 hl ha hu h h').pt := by
  refine List.map_injective_iff.2 Subtype.val_injective (h1.trans ?_)
  rw [List.map_map]; rfl

end Marked

/-! ## 4. The decoration and the orientation of the chart of the floor -/

section Deco

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x₀ x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet}

/-- At the centre the transport of the decorations is the action of an isomorphism. -/
theorem exists_iso_transport (X : ChartData δ) {p : X.Sp 0} (hp : p ∈ X.O) (h : p = X.center) : ∃ f : Iso (bld X.hB) (X.glued p hp), ∀ c : DecoClass bp (bld X.hB), DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt f c = ChartData.transport bp hp c := by
  subst h
  obtain ⟨F, hF⟩ := X.exists_isoCenter
  refine ⟨F, fun c => ?_⟩
  refine congrArg (fun e : DecoClass bp (bld X.hB) ≃ DecoClass bp (X.glued X.center hp) => e c) (DecoMap.map_congr (decoMap bp hp) (DecoMap.ofIso le_rfl (δ.δ 0).pos (δ.δ 0).lt F) (fun y _ => hF y) fun y _ v => ⟨1, one_pos, ?_⟩)
  rw [one_smul, decoMap_L_center]
  exact congrArg (fun L : E2 →L[ℝ] E2 => L v) (D_centre X hF y)

/-- **An isomorphism of `v` with the building at the centre of the chart of `S`**, for an isomorphism `f_v` of `v` with the building over `x` in a trivialization `T`: it carries the decoration `c` to the decoration `c₀` of the chart if and only if `c₀` gives the decoration `f_v c` at `x`. -/
theorem CentreSetup.exists_iso_deco (S : CentreSetup a 𝔉 bp hx) (T : ChartTriv a x₀) (hy : x ∈ T.V) {v : Building H 3 (δ.δ 0).δ} (fv : Iso v (T.bld x)) :
    ∃ fS : Iso v S.T.i.X.centreBuilding, ∀ (c : DecoClass bp v) (c₀ : DecoClass bp (bld S.T.i.X.hB)), DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt fS c = c₀ ↔
      (ModelDeco.inTriv S.T S.T.mem).symm (ChartData.transport bp (S.T.pt x).2 c₀) = (ModelDeco.inTriv T hy).symm (DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt fv c) := by
  obtain ⟨h0, hh⟩ := exists_iso_transport (bp := bp) S.T.i.X (S.T.pt x).2 S.centred
  let g : (S.T.bld x).Iso (T.bld x) := ChartTriv.morIso (T := S.T) (T' := T) (a.S.A.X.unit x) (a.S.A.X.src_unit x) (a.S.A.X.tgt_unit x) S.T.mem hy
  have key : ∀ c : DecoClass bp (S.T.bld x), ModelDeco.inTriv T hy ((ModelDeco.inTriv S.T S.T.mem).symm c) = DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt g c := fun c => by
    have h1 := ModelDeco.inTriv_act (bp := bp) (a.S.A.X.src_unit x) (a.S.A.X.tgt_unit x) S.T T S.T.mem hy ((ModelDeco.inTriv S.T S.T.mem).symm c)
    rw [ModelDeco.act_unit, Equiv.apply_symm_apply] at h1
    exact h1
  let G : Iso (bld S.T.i.X.hB) (T.bld x) := h0.trans g
  have hG : (fv.trans G.symm).trans G = fv := Building.Iso.ext (NodedSurface.Iso.ext fun z => G.φ.φ.apply_symm_apply _)
  have h2 : ∀ c, DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt G c = ModelDeco.inTriv T hy ((ModelDeco.inTriv S.T S.T.mem).symm (ChartData.transport bp (S.T.pt x).2 c)) := fun c => by
    rw [key, ← hh]; exact DecoClass.mapIso_trans _ _ _ _ _ c
  refine ⟨fv.trans G.symm, fun c c₀ => ?_⟩
  rw [Equiv.eq_symm_apply, ← h2, ← (DecoClass.mapIso (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt G).injective.eq_iff, ← DecoClass.mapIso_trans, hG]
  exact eq_comm

end Deco

section Limit

variable [HasProperEmbedding E Q] [CompactSpace Q] {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {R : CRRep δ} {hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {hX : R.S.A.X.PObj.IsTame} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough}
  {hn : 2 ≤ n} {hb : 𝔉.IsBased bp}

/-- **The orientation of `S` is the one of `limDeco`** for the decoration `f_v d`, at an object whose building has one floor and no nodes. -/
theorem CentreSetup.or_eq_limDeco (hC : CentreContinuous hd hX hF hft hsec hn hb) {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hys) (hs : R.S.A.X.PObj.levelVal 1 x ∈ floorSet R)
    (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) {v : Building H 3 (δ.δ 0).δ} (fv : Iso v (T.bld (R.S.A.X.PObj.levelVal 1 x))) (d : NumDeco bp v) (h : S.deco = (ModelDeco.inTriv T T.mem).symm (DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt fv d.cls)) :
    S.or hd hF hsec = limDeco hd hX hF hft hsec hn hb x T (d.toDeco.map fv) hys := by
  obtain ⟨e', h3, h4⟩ := exists_mapNum fv d
  rw [← h3, limDeco_eq_decoOrx hC, decoOrx_eq_centreOrx hC T.mem hys hs, ← h4, ← h]
  exact CentreSetup.or_eq_centreOrx hn hb hs S

end Limit

/-! ## 5. The curves of a floor and the chart of `S` -/

section Main

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet}

/-- **The curves of the part `i` of the building at the centre of `X` are the surface of the chart of `S`.** Here `g : X → β` is an isomorphism, `φ₀ : v → β` the inclusion of a floor, `d` a decoration of `v`, `ρ` are rays on `X`. There is an isomorphism `f_S` of `v` with the building of the chart of `S` which carries `d` to the decoration of `S`, and an isomorphism `e` of the
curves with the surface of the chart of `S`, over `g`, `φ₀` and `f_S`, which respects the punctures and the weights, the map to `ℝ` up to a shift `r` and the map to `Q`. The order of `S` comes from an order `l₀` of the punctures of the curves, and this is the order of `d`; and coordinates with the markers `ρ` have the markers of `S`. -/
def CentreSetup.HasCurveIso (S : CentreSetup a 𝔉 bp hx) (X : ChartData δ) (i : Bool) {v β : Building H 3 (δ.δ 0).δ} (g : Iso X.centreBuilding β) (φ₀ : v.dom.S → β.dom.S) (d : NumDeco bp v) (ρ : X.Srf.S → E2) : Prop :=
  ∃ (fS : Iso v S.T.i.X.centreBuilding) (_ : (DecoMap.ofIso (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt fS).Rel d S.d) (e : ((X.partLev i).cylPart.surf true).Iso S.T.i.X.Srf) (hc : CompatOn e ((X.partLev i).cylPart.sys true) (endSystem δ S.T.i.X.hB)) (r : ℝ)
    (ha : ∀ z ∉ ((X.partLev i).cylPart.sys true).pts, X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val true z)) = S.T.i.X.B.a (e.φ z) + (fun _ => r) z)
    (hu : ∀ z ∉ ((X.partLev i).cylPart.sys true).pts, X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val true z)) = S.T.i.X.B.u (e.φ z))
    (l₀ : List ((X.partLev i).cylPart.sys true).Γ),
    (∀ y, ∀ z, e.φ z = fS.φ.φ y → φ₀ y = g.φ.φ (X.floorPart.val i ((X.partLev i).cylPart.val true z))) ∧ l₀.Nodup ∧ (∀ x, x ∈ l₀) ∧
    l₀.map (fun x => (g.φ.φ (X.floorPart.val i ((X.partLev i).cylPart.val true x.1)) : β.dom.S)) = d.toDeco.ends.map (fun y => φ₀ y) ∧
    ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {Φ : Q → κ → ℝ} (𝒜 : SFT.Fredholm.Ambient J Φ) (h₀ : ((X.partLev i).cylPart.sys true).IsSmoothCylMap J.Jtilde (fun z => X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val true z))) fun z => X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val true z))),
      S.l = l₀.map (along_map hc 𝒜 (IsLocallyConstant.const r) ha hu h₀ S.h).pt ∧
      ∀ {𝒪 : OrbitData ((X.partLev i).cylPart.sys true) J (fun z => X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val true z))) fun z => X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val true z))},
        𝒪.Marked (fun z => ρ (X.floorPart.val i ((X.partLev i).cylPart.val true z))) → ∀ x, Angle (𝒪.φ x) (e.chart (S.𝒪.φ ((along_map hc 𝒜 (IsLocallyConstant.const r) ha hu h₀ S.h).pt x))) 0

theorem isFree_of_mem_punct {v : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) {x : v.dom.S} (hx : x ∈ v.data.punct) : v.IsFree x := by
  have h1 : ∀ z z', ¬ v.data.IsIface z z' := fun z z' h => by
    have h2 := h.2
    have h3 := v.isBuilding.floor_le z'
    omega
  rcases hx with (h | ⟨z', h⟩) | (h | ⟨z', h⟩)
  exacts [Or.inl h, (h1 _ _ h).elim, Or.inr h, (h1 _ _ h).elim]

/-- **The isomorphism exists** if `v` is the floor `0` (`i = false`) or `1` (`i = true`) of a building `γ`, with the inclusion `ι`, and `f : γ → β` is an isomorphism, for each isomorphism `f_S` which carries `d` to the decoration of `S`, and rays `ρ` which correspond to the rays of `d` in `β`. -/
theorem CentreSetup.hasCurveIso (S : CentreSetup a 𝔉 bp hx) (X : ChartData δ) (ht : X.B.top = 1) (i : Bool) {v γ β : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) {ι : v.dom.S → γ.dom.S} (hι : BuildingData.Agree ι v.data γ.data (cond i 1 0)) (htm : ∀ y t, tm v.dom γ.dom ι y t = t)
    (hr : range ι = γ.floorPart (cond i 1 0)) (g : Iso X.centreBuilding β) (f : Iso γ β) (fS : Iso v S.T.i.X.centreBuilding) {d : NumDeco bp v} (hS : (DecoMap.ofIso (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt fS).Rel d S.d)
    {ρ : X.Srf.S → E2} {ρβ : β.dom.S → E2} (h1 : ∀ x ∈ X.B.punct, ∃ r : ℝ, 0 < r ∧ ρβ (g.φ.φ x) = r • g.φ.D x (ρ x)) (h2 : ∀ y, ρβ (f.φ.φ (ι y)) = f.φ.D (ι y) (d.ray y)) : S.HasCurveIso X i g (fun y => f.φ.φ (ι y)) d ρ := by
  have hκ := isPartOf_curves X i
  obtain ⟨τ, hτ⟩ := exists_iso_curves X ht i hι hr g f
  have hc := hκ.compatOn hι hτ fS
  obtain ⟨r, ha⟩ := hκ.exists_shift hι hτ fS hv
  have hu := fun z (hz : z ∉ ((X.partLev i).cylPart.sys true).pts) => hκ.map_u hι hτ fS hz
  have hem : S.d.toDeco.ends = d.toDeco.ends.map fS.φ.φ := (congrArg₂ (· ++ ·) hS.2.1 hS.1).trans List.map_append.symm
  have hfree : ∀ y ∈ v.data.punct, v.IsFree y := fun y hy => isFree_of_mem_punct hv hy
  obtain ⟨l₀, l1, l2, l3⟩ := exists_order hc S.nodup S.all
  have l4 : l₀.map (fun x => τ.φ x.1) = d.toDeco.ends := by
    refine List.map_injective_iff.2 fS.φ.φ.injective ?_
    exact (List.map_map ..).trans (l3.symm.trans (Eq.trans S.order hem))
  refine ⟨fS, hS, τ.trans fS.φ, hc, r, ha, hu, l₀, fun y z hz => ?_, l1, l2, ?_, fun 𝒜 h₀ => ⟨order_eq hc 𝒜 (IsLocallyConstant.const r) ha hu h₀ S.h l3, fun hm => ?_⟩⟩
  · obtain rfl : τ.φ z = y := fS.φ.φ.injective hz
    exact hτ z
  · rw [← l4, List.map_map]
    exact List.map_congr_left fun x _ => (hτ x.1).symm
  · exact angle_of_marked hc _ (IsLocallyConstant.const r) ha hu h₀ S.h hm S.marked fun z hz => hκ.ray hι htm hτ fS (ρw := S.d.ray) h1 h2 (fun y hy => hS.2.2.2 y (hfree y hy)) hz

section Join

variable {v u β : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {f : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β} {d : Deco bp v} {d' : Deco bp u} {eβ : Deco bp β} (X : ChartData δ) (g : Iso X.centreBuilding β)
  {ρ : X.Srf.S → E2} (h1 : ∀ x ∈ X.B.punct, ∃ r : ℝ, 0 < r ∧ eβ.ray (g.φ.φ x) = r • g.φ.D x (ρ x)) {x₀ : a.S.A.Obj} (S : CentreSetup a 𝔉 bp hx) (T : ChartTriv a x₀) (hy : x ∈ T.V)

include h1 in
/-- **The lower floor of a joined building.** `X` is a chart whose centre is isomorphic to the joined building; `S` are the choices at an object `x` over `v`, for the image of `d` under an isomorphism `f_v` of `v` with the building over `x`. -/
theorem CentreSetup.hasCurveIso_low (he : IsJoinDeco f d d' eβ) (nv : ∀ y, ¬ v.data.IsTrivialCyl y) (fv : Iso v (T.bld x)) (hS : S.deco = (ModelDeco.inTriv T hy).symm (DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt fv d.num.cls)) :
    S.HasCurveIso X false g (fun y => f.φ.φ (Building.joinLow hv hu M y)) d.num ρ := by
  obtain ⟨fS, h⟩ := S.exists_iso_deco T hy fv
  exact S.hasCurveIso X (top_eq_one_of_join (f := f) g) false hv (agree_joinLow hv hu M) (fun y t => tm_joinLow y t) (range_joinLow hv hu M nv) g f fS ((DecoClass.mapIso_mk_iff _ _ _ fS).1 ((h _ _).2 hS)) h1 he.ray_low

include h1 in
/-- **The upper floor of a joined building.** -/
theorem CentreSetup.hasCurveIso_upp (he : IsJoinDeco f d d' eβ) (nu : ∀ y, ¬ u.data.IsTrivialCyl y) (fu : Iso u (T.bld x)) (hS : S.deco = (ModelDeco.inTriv T hy).symm (DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt fu d'.num.cls)) :
    S.HasCurveIso X true g (fun y => f.φ.φ (Building.joinUpp hv hu M y)) d'.num ρ := by
  obtain ⟨fS, h⟩ := S.exists_iso_deco T hy fu
  exact S.hasCurveIso X (top_eq_one_of_join (f := f) g) true hu (agree_joinUpp hv hu M) (fun y t => tm_joinUpp y t) (range_joinUpp hv hu M nu) g f fS ((DecoClass.mapIso_mk_iff _ _ _ fS).1 ((h _ _).2 hS)) h1 he.ray_upp

end Join

end Main

end SFT
