import SFT.Orientation.EmbeddingChange
import SFT.Orientation.PointIso
import SFT.Orientation.NeckGluedChart

/-!
# The glued surface and the chart centred at the glued building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15, §18.3 and §18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

`X'` is a chart, `p₀'` is a point of it, and the building at `p₀'` is isomorphic to the centre `y` of another chart `X`, which has one floor. So the glued surface of `X'` at `p₀'` and the surface of `y` carry the same map, up to a shift, but the linearized operators are written with two embeddings of `Q`. If the map is not holomorphic, these operators agree only up to a term of order zero.

* `MapOn.IsoTo`: an isomorphism of a surface with a map to the centre of `X`. **`exists_isoTo`**: the isomorphism of the buildings gives one, and it maps `[z]` to the point `x` with `Φ₀ [x] = [z]`. `GluedMaps.exists_isoTo`: the same for a member of the family of a chart.
* **`MapOn.IsoTo.exists_embed`**: isomorphisms of the sections and of the forms with `(𝔞 v)(e(z)) = g_z v(z)`, `g_z (r, TΦ' v) = (r, TΦ v)`, which take one operator to the other up to a compact operator, and the orientation `mapOr` to `mapOr`.
* `GluedMaps.toGlued_D`: the operators of the family of surfaces with necks are those of the glued maps.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold.CylinderSobolev SFT.Fredholm SFT.Glue

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame NeckSurf BuildingDisks NodedSurface SFT.Filler ChartData BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {X X' : ChartData δ}

/-! ## 1. The isomorphism of the surfaces -/

/-- **An isomorphism of the surface of `S` to the centre of `X`**: the ends and their weights correspond to each other, and the maps are equal up to the shift `r`. -/
structure MapOn.IsoTo (S : MapOn X') (X : ChartData δ) (e : (MultiDisks.glued X'.𝓕.𝔅.𝒟 S.1.1.1 S.1.2).Iso X.Srf) (r : ℝ) : Prop where
  compat : CompatOn e S.2.1 (endSystem δ X.hB)
  a_eq : ∀ z ∉ S.2.1.pts, S.2.2.1 z = X.B.a (e.φ z) + r
  u_eq : ∀ z ∉ S.2.1.pts, S.2.2.2 z = X.B.u (e.φ z)

/-- The end systems of isomorphic buildings correspond to each other. -/
theorem compatOn_building {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) : CompatOn f.φ (α.ends δ) (β.ends δ) := by
  have hp : ∀ x, x ∈ α.data.punct ↔ f.φ.φ x ∈ β.data.punct := fun x => Set.ext_iff.1 (f.rel.punct.symm.trans (BuildingData.punct_pull (B := β.data) (e := f.φ))) x
  refine ⟨hp, fun x y => ?_, fun m x _ => congrArg (δ.δ m).δ (f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt x).symm⟩
  have h1 : s(x, y) ∈ α.dom.nodes ↔ s(f.φ.φ x, f.φ.φ y) ∈ β.dom.nodes := by
    have h2 : Sym2.map f.φ.φ '' α.dom.nodes = β.dom.nodes := f.φ.nodes
    rw [← h2]
    exact ((Sym2.map.injective f.φ.φ.injective).mem_set_image (a := s(x, y))).symm
  refine and_congr h1 ?_
  simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
  exact and_congr (not_congr (hp x)) (not_congr (hp y))

/-- **The glued surface at `p₀'` is isomorphic to the centre of `X`**, with its ends and its map up to a shift, if the building at `p₀'` is isomorphic to the building at the centre of `X`, which has one floor. A point `[z]` corresponds to the point `x` with `Φ₀ [x] = [z]`. -/
theorem exists_isoTo {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} (Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')) (hT : X.B.top = 0) :
    ∃ e r, (chartMap hp').IsoTo X e r ∧ ∀ (x : X.Srf.S) (z : (NodedSurface.sigma X'.Y).S), e.φ (MultiDisks.proj X'.𝓕.𝔅.𝒟 (chartMap hp').1.1.1 (chartMap hp').1.2 z) = x ↔ Φ₀.φ.φ (ChartData.pr X.center x) = ChartData.pr p₀' z := by
  obtain ⟨c, hc⟩ := (toPt Φ₀).comm_a
  have key : ∀ z : (X'.glued p₀' hp').dom.S, (toPt Φ₀).φ.φ ((toPt Φ₀).φ.symm.φ z) = z := fun z => (toPt Φ₀).φ.φ.apply_symm_apply z
  have h0 := (compatOn_building (toPt Φ₀)).symm
  have hp : ∀ z ∉ (chartMap hp').2.1.pts, (toPt Φ₀).φ.symm.φ z ∉ X.B.punct := fun z hz h1 => hz (Or.inl ((h0.Γ z).2 h1))
  refine ⟨(toPt Φ₀).φ.symm, c 0, ⟨h0, fun z hz => ?_, fun z hz => ?_⟩, fun x z => ?_⟩
  · have h1 := hc _ (hp z hz)
    have h2 : X.B.floor ((toPt Φ₀).φ.symm.φ z) = 0 := Nat.le_zero.1 ((X.hB.floor_le _).trans hT.le)
    exact (congrArg (X'.glued p₀' hp').data.a (key z)).symm.trans (h1.trans (congrArg (fun k => X.B.a ((toPt Φ₀).φ.symm.φ z) + c k) h2))
  · exact (congrArg (X'.glued p₀' hp').data.u (key z)).symm.trans ((toPt Φ₀).comm_u _ (hp z hz))
  · rw [← toPt_apply]
    exact ((toPt Φ₀).φ.φ.toEquiv.symm_apply_eq).trans eq_comm

/-- **A member of the family of glued maps of a chart** is isomorphic to the centre of `X`, if its building is. -/
theorem GluedMaps.exists_isoTo {hk : ∀ c, (X'.𝓕.𝔅.𝒟 c).AgreesOn (X'.Y c).j} {κ : Type} (𝒢 : GluedMaps hk κ) {t : κ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} (h1 : 𝒢.mapOn t = chartMap hp') (Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')) (hT : X.B.top = 0) :
    ∃ e r, (𝒢.mapOn t).IsoTo X e r ∧ ∀ (x : X.Srf.S) (z : (NodedSurface.sigma X'.Y).S), e.φ (𝒢.pr t z) = x ↔ Φ₀.φ.φ (ChartData.pr X.center x) = ChartData.pr p₀' z := by
  have h2 : ∃ e r, (𝒢.mapOn t).IsoTo X e r ∧ ∀ (x : X.Srf.S) (z : (NodedSurface.sigma X'.Y).S), e.φ (MultiDisks.proj X'.𝓕.𝔅.𝒟 (𝒢.mapOn t).1.1.1 (𝒢.mapOn t).1.2 z) = x ↔ Φ₀.φ.φ (ChartData.pr X.center x) = ChartData.pr p₀' z := by
    rw [h1]; exact SFT.Orientation.exists_isoTo Φ₀ hT
  exact h2

/-! ## 2. The operators -/

section Embed

variable {S : MapOn X'} {e : (MultiDisks.glued X'.𝓕.𝔅.𝒟 S.1.1.1 S.1.2).Iso X.Srf} {r : ℝ} (hS : S.IsoTo X e r) (𝒜' : Ambient J (emC X'.L)) (𝒜 : Ambient J (emC X.L)) (h' : S.2.1.IsSmoothCylMap J.Jtilde S.2.2.1 S.2.2.2) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u)
  [Fintype S.2.1.Γ] [DecidableEq S.2.1.Γ] [Fintype (endSystem δ X.hB).Γ] [DecidableEq (endSystem δ X.hB).Γ] {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} {𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u} (hU : 𝒪.Uses 𝔉 m)

/-- The data at the punctures of the surface of `S`, from those of the centre of `X`. -/
def MapOn.IsoTo.pull (𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u) : OrbitData S.2.1 J S.2.2.1 S.2.2.2 := 𝒪.pull hS.compat 𝒜' (IsLocallyConstant.const r) hS.a_eq hS.u_eq h' h

include hU in
theorem MapOn.IsoTo.uses : (hS.pull 𝒜' h' h 𝒪).Uses 𝔉 m := hU.pull hS.compat 𝒜' (IsLocallyConstant.const r) hS.a_eq hS.u_eq h' h

/-- **The operators of one map in two embeddings.** `S` is a surface with a map, for example a glued surface of the chart `X'`, and `e` an isomorphism to the centre of `X`. There are isomorphisms `𝔞` of the sections and `𝔤` of the forms with `(𝔞 v)(e(z)) = g_z v(z)` and `(𝔤 ξ)(e(z)) (Te w) = g_z (ξ(z) w)`,
where `g_z (r, TΦ' v) = (r, TΦ v)`. They take the operator of `S` to the one of `X` up to a compact operator, and the orientation of the first to the one of the second, if the orders `l'` and `l` of the ends correspond to each other. -/
theorem MapOn.IsoTo.exists_embed {l' : List S.2.1.Γ} (hn : l'.Nodup) (hn' : ∀ x, x ∈ l') {l : List (endSystem δ X.hB).Γ} (hm : l.Nodup) (hm' : ∀ x, x ∈ l) (hl : l.map Subtype.val = l'.map fun x => e.φ x.1) :
    ∃ (g : (MultiDisks.glued X'.𝓕.𝔅.𝒟 S.1.1.1 S.1.2).S → ℝ × (Fin X'.N → ℝ) →L[ℝ] ℝ × (Fin X.N → ℝ)) (𝔞 : (sec (isMatched_mapBundle 𝒜' h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m ≃L[ℝ] (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)
      (𝔤 : ((mapBundle 𝒜' h').sp ℓ hℓ) m ≃L[ℝ] ((mapBundle 𝒜 h).sp ℓ hℓ) m) (hN : Near 𝔞 𝔤 (floorSec 𝒜' h' (hS.pull 𝒜' h' h 𝒪).hasOrbitEnds hℓ m) (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m)),
      (∀ z ∉ S.2.1.pts, ∀ s v, g z (s, tanMap E (emC X'.L) (S.2.2.2 z) v) = (s, tanMap E (emC X.L) (S.2.2.2 z) v)) ∧
      (∀ v z, sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m (e.φ z) (𝔞 v) = g z (sev (isMatched_mapBundle 𝒜' h') (hℓ.trans (Nat.le_succ ℓ)) m z v)) ∧
      (∀ ξ z w, (mapBundle 𝒜 h).ev hℓ m (e.φ z) (𝔤 ξ) (e.D z w) = g z ((mapBundle 𝒜' h').ev hℓ m z ξ w)) ∧
      glue hN (mapOr 𝒜' h' hℓ (hS.uses 𝒜' h' h hU) hn hn') = mapOr 𝒜 h hℓ hU hm hm' :=
  exists_mapOr_iso_embed 𝒜' 𝒜 h' hℓ hn hn' hS.compat (IsLocallyConstant.const r) hS.a_eq hS.u_eq h hU (List.map_injective_iff.2 Subtype.val_injective (hl.trans (by rw [List.map_map]; rfl))) hm hm'

end Embed

/-! ## 3. The family of surfaces with necks -/

section Family

variable {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {M : ℕ} {e : Fin M ≃ Pr X.B} {T : ∀ j, PairFrameAt 𝒜 h j} {m : ℕ} {ℓ : ℕ} (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hℓ : 2 ≤ ℓ) {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ}
  {lam : ∀ i, Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (ℓ + m + 1) ((fun i => ((framePairs_nbF e T m).pos i).le) i) →L[ℝ] kerLoops (sumCS (stdCS (n - 1))) (T (e i)).S.1} {c₀ : Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] (((mapBundle 𝒜 h.free).sp ℓ hℓ) m)}
  {hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j} {κ : Type}

/-- **The operators of the family `Glued` of a chart** are the operators of the glued maps on the sections. -/
theorem GluedMaps.toGlued_D (𝒢 : GluedMaps hk κ) [∀ t, Fintype (𝒢.W' t).Γ] (ho : ∀ t, HasOrbitEnds (𝒢.W' t) J (𝒢.a' t) (𝒢.u' t))
    (al : ∀ t, SurfLoc (mapBundle 𝒜 h.free) (mapBundle 𝒜 (𝒢.smooth t)) (mapTerm 𝒜 X.B.a X.B.u) (mapTerm 𝒜 (𝒢.a' t) (𝒢.u' t))) (N : ∀ t, NeckSurf (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (al t) (nbF e T) (fun _ => sumCS (stdCS (n - 1))) (𝒢.R e t))
    (β : κ → Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] ((sec (isMatched_mapBundle 𝒜 h.free) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)) (hβ : ∀ t, (N t).IsCst (isMatched_mapBundle 𝒜 h.free) hℓ (β t))
    (T₁ : ∀ t, (Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)) ≃L[ℝ] ((sec (isMatched_mapBundle 𝒜 (𝒢.smooth t)) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti (fun _ => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) (ℓ + m + 1) (fun i => ((framePairs_nbF e T m).pos i).le))
    (T₂ : ∀ t, (((mapBundle 𝒜 h.free).sp ℓ hℓ) m) ≃L[ℝ] (((mapBundle 𝒜 (𝒢.smooth t)).sp ℓ hℓ) m) × AntiF (fun _ => SumV (GWMemoir.StdE (n - 1))) (ℓ + m) (fun i => ((framePairs_nbF e T m).pos i).le))
    (h₁ : ∀ t, (N t).GlueS (fun i => ((framePairs_nbF e T m).pos i).le) (isMatched_mapBundle 𝒜 h.free) (isMatched_mapBundle 𝒜 (𝒢.smooth t)) hℓ (weight_nbF e T m) hM lam (β t) (T₁ t)) (h₂ : ∀ t, (N t).GlueF (fun i => ((framePairs_nbF e T m).pos i).le) hℓ (weight_nbF e T m) hM (T₂ t))
    (nr : ∀ t, Near (T₁ t) (T₂ t) (colsOp c₀ (crF m (isMatched_mapBundle 𝒜 h.free) hℓ (isZeroOrder_mapTerm 𝒜 h.free) (hasFrame_centre h hB)))
      (prodOp (crF m (isMatched_mapBundle 𝒜 (𝒢.smooth t)) hℓ (isZeroOrder_mapTerm 𝒜 (𝒢.smooth t)) (hasFrame_glued 𝒜 (𝒢.smooth t) (ho t))) (antiAll (hδ := (fun i => ((framePairs_nbF e T m).pos i).le)) (S := fun i => (T (e i)).S) (framePairs_nbF e T m).pos (framePairs_nbF e T m).gap (ℓ + m)))) (t : κ) :
    (𝒢.toGlued (c₀ := c₀) hB hℓ ho al N β hβ T₁ T₂ h₁ h₂ nr).D t = floorSec 𝒜 (𝒢.smooth t) (ho t) hℓ m := rfl

end Family

end SFT.Orientation
