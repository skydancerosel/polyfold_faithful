import SFT.Perturbation.DecompositionInput
import SFT.Perturbation.PieceLimitsTrivial
import SFT.Building.IndexGlueC1

/-!
# The hypotheses of the decomposition near the centre of a chart

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13.

`X` is a chart, `𝔛` a system of pieces of its building, and `(τ, p)` is near `(τ₀, centre)`.

* `cylJoined_of_trivial`: the two punctures of a trivial cylinder are joined.
* **`PieceInput.rawConst_eq`**: the constants of the pairs inside the pieces are the gluing parameters of the members of the families of the pieces.
* **`PieceInput.eventually_intertwines`**: the embeddings of the pieces are holomorphic for `j(v')` and the structures of the members.
* `iface_glued`: pairs which are not glued and are punctures give interface pairs of the glued building.
* `eventually_rawTo_dom`: `eventually_rawTo` with values in the part of the surface which is not removed.
* **`PieceInput.eventually_trivial`**: a component of the glued surface which does not meet the image of the pieces is a trivial cylinder.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

/-! ## 1. Trivial cylinders -/

section Cyl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q]

theorem cylJoined_of_trivial {X : NodedSurface} {B : BuildingData H X} {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀) {t t' : X.S} (ht : t ∈ B.punct) (ht' : t' ∈ B.punct) (hne : t ≠ t') (hc : t' ∈ connectedComponent t) (h : B.IsTrivialCyl t) :
    CylJoined B t t' := by
  obtain ⟨z, hz, z', hz', m1, m2, -, -, h1, h2⟩ := BuildingData.IsTrivialCyl.exists_punct hB h
  have hc' : connectedComponent t' = connectedComponent t := (connectedComponent_eq hc).symm
  have ht₀ : B.IsTrivialCyl t' := (BuildingData.isTrivialCyl_congr hc').2 h
  rcases ht with a | a <;> rcases ht' with b | b
  · exact absurd ((h1 t a mem_connectedComponent).trans (h1 t' b hc).symm) hne
  · exact .single (Or.inr (Or.inr ⟨b, a, hc' ▸ mem_connectedComponent, ht₀⟩))
  · exact .single (Or.inr (Or.inl ⟨a, b, hc, h⟩))
  · exact absurd ((h2 t a mem_connectedComponent).trans (h2 t' b hc).symm) hne

theorem cylJoined_equivalence {X : NodedSurface} (B : BuildingData H X) : Equivalence (CylJoined B) := ⟨fun _ => .refl, fun h => h.symm, fun h h' => h.trans h'⟩

end Cyl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {X : ChartData δ} {K : Type} (𝔛 : PieceInput X K) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ} (S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀)

/-! ## 2. The members of the families of the pieces -/

/-- **`q_b` has the parameters of the piece `b`** of the member `p` of the chart, for `z = (τ, p)`: the gluing parameters `b(z)` and the deformation `λ_b(v'(z))`. -/
structure PieceInput.IsPar (z : Λ × X.Sp 0) (q : ∀ b, (𝔛.fam b).Sp 0) : Prop where
  a : ∀ b, (q b).1.2.1 = nodeB S (𝔛.e b) z
  v : ∀ b, (q b).2 = pieceDef S (𝔛.lam b) z
  dom : ∀ b, (q b).1 ∈ glueDom (𝔛.hC b)

variable {𝔛 S}

/-- **The constants of the pairs inside the pieces.** -/
theorem PieceInput.rawConst_eq {z : Λ × X.Sp 0} {q : ∀ b, (𝔛.fam b).Sp 0} (hq : 𝔛.IsPar S z q) (b : K) (c' : 𝔛.I' b) (x' : nodalPts (𝔛.Y' b c')) (i : X.I) (x : nodalPts (X.Y i)) (h : 𝔛.e b ⟨c', x'.1⟩ = ⟨i, x.1⟩) :
    rawConst S z i (nodeOf x) = (gluePar (q b).1 c').at' x' := by
  have hm : s((⟨c', x'.1⟩ : (NodedSurface.sigma (𝔛.Y' b)).S), ⟨c', (partner x').1⟩) ∈ (NodedSurface.sigma (𝔛.Y' b)).nodes := mem_nodes_sigma.2 ⟨c', x', rfl, rfl⟩
  have hnp : ∀ y ∈ s((⟨c', x'.1⟩ : (NodedSurface.sigma (𝔛.Y' b)).S), ⟨c', (partner x').1⟩), y ∉ (𝔛.C b).punct := by
    have h1 : (𝔛.C b).IsNode ⟨c', x'.1⟩ ⟨c', (partner x').1⟩ := by
      rcases (𝔛.hC b).floor_node _ _ hm with a | a
      · exact ⟨hm, a⟩
      · exact a.elim (fun a => isEmptyElim (⟨(_, _), a⟩ : IfacePair (𝔛.C b))) fun a => isEmptyElim (⟨(_, _), a⟩ : IfacePair (𝔛.C b))
    have h2 : (𝔛.C b).IsNode ⟨c', (partner x').1⟩ ⟨c', x'.1⟩ := ⟨Sym2.eq_swap ▸ h1.1, h1.2.symm⟩
    intro y hy
    rcases Sym2.mem_iff.1 hy with rfl | rfl
    exacts [BuildingData.IsBuilding.notMem_punct (𝔛.hC b) h1, BuildingData.IsBuilding.notMem_punct (𝔛.hC b) h2]
  let k : FloorNode (𝔛.C b) := ⟨_, hm, hnp⟩
  refine Eq.trans ?_ (((GlueReg.of_mem (hq.dom b)).at_eq c' x').trans (congrArg gluingConst ((glPar_node (q b).1 k).trans (congrFun (hq.a b) k)))).symm
  change gluingConst ((S i).b (splitPar X.𝓕 i z) (nodeOf x)) = _
  refine congrArg gluingConst ?_
  rcases Sym2.mem_iff.1 (nodeL_mem k) with hk | hk
  · exact (nodeB_eq S z k ((congrArg _ hk).trans h)).symm
  · obtain ⟨i', x₁, h2, h3⟩ := mem_nodes_sigma.1 ((𝔛.hR b).node _ _ ⟨hm, by
      rcases (𝔛.hC b).floor_node _ _ hm with a | a
      · exact a
      · exact a.elim (fun a => isEmptyElim (⟨(_, _), a⟩ : IfacePair (𝔛.C b))) fun a => isEmptyElim (⟨(_, _), a⟩ : IfacePair (𝔛.C b))⟩).1
    rw [h] at h2
    obtain ⟨rfl, h4⟩ := Sigma.mk.inj h2
    obtain rfl : x = x₁ := Subtype.ext (eq_of_heq h4)
    exact (congrArg ((S i).b (splitPar X.𝓕 i z)) (nodeOf_partner x)).symm.trans (nodeB_eq S z k (x := partner x) ((congrArg _ hk).trans h3)).symm

/-- The deformations `v'` tend to `0`. -/
theorem tendsto_rawDef : Tendsto (fun z : Λ × X.Sp 0 => (fun c => (S c).v (splitPar X.𝓕 c z) : X.𝓕.DefPar)) (𝓝 (τ₀, X.center)) (𝓝 0) :=
  tendsto_pi_nhds.2 fun c => (continuous_snd.tendsto _).comp (tendsto_rawPar (𝓕 := X.𝓕) S X.v₀ c)

/-- **The embeddings of the pieces are holomorphic** for the structures of the members. -/
theorem PieceInput.eventually_intertwines [Finite K] : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ q : ∀ b, (𝔛.fam b).Sp 0, 𝔛.IsPar S z q → ∀ b y,
    Intertwines (sigmaACS fun c' => ((𝔛.𝓕' b).S.G c').𝔡.j ((𝔛.𝓕' b).parO (q b) c').1.2) (sigmaACS fun c => (X.𝓕.S.G c).𝔡.j (rawPar S z c).2) (𝔛.e b) y := by
  have g1 : Tendsto (fun z : Λ × X.Sp 0 => ((X.𝓕.famPar z.2, z.1) : ParOf X × Λ)) (𝓝 (τ₀, X.center)) (𝓝 (0, τ₀)) :=
    Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun c => (continuous_snd.tendsto _).comp (tendsto_splitPar (𝓕 := X.𝓕) (τ₀ := τ₀) X.v₀ c)) (continuous_fst.tendsto _)
  have h1 : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ b c', parP (𝓕' := 𝔛.𝓕' b) S (𝔛.lam b) (𝔛.e b) (X.𝓕.famPar z.2, z.1) c' ∈ ((𝔛.𝓕' b).T.F c').O := eventually_all.2 fun b => eventually_all.2 fun c' => by
    have a1 := (contDiffAt_parP (𝓕' := 𝔛.𝓕' b) S (𝔛.lam b) (𝔛.e b)).self_of_nhds.continuousAt
    have a2 := (parP_zero (𝓕' := 𝔛.𝓕' b) S (𝔛.lam b) (𝔛.e b)).self_of_nhds
    have a3 := a1.tendsto.comp g1
    rw [a2] at a3
    exact ((continuous_apply c').tendsto _ |>.comp a3).eventually (((𝔛.𝓕' b).T.F c').isOpen_O.mem_nhds ((𝔛.𝓕' b).T.F c').zero_mem)
  filter_upwards [h1, (tendsto_rawDef (S := S)).eventually 𝔛.hol] with z a1 a2 q hq b y
  have e1 : ∀ c', ((𝔛.𝓕' b).parO (q b) c').1.2 = 𝔛.lam b (fun c => (S c).v (splitPar X.𝓕 c z)) c' := fun c' => by
    have h2 := famPar_eq_parP S (𝔛.lam b) (hq.a b) (hq.v b)
    have h3 : (𝔛.𝓕' b).famPar (q b) c' ∈ ((𝔛.𝓕' b).T.F c').O := by rw [h2]; exact a1 b c'
    refine (congrArg Prod.snd (optO_val _ h3)).trans ?_
    change (q b).2 c' = _
    rw [hq.v b]; rfl
  have e2 : (fun c' => ((𝔛.𝓕' b).S.G c').𝔡.j ((𝔛.𝓕' b).parO (q b) c').1.2) = fun c' => ((𝔛.𝓕' b).S.G c').𝔡.j (𝔛.lam b (fun c => (S c).v (splitPar X.𝓕 c z)) c') := funext fun c' => by rw [e1]
  rw [e2]; exact a2 b y

/-! ## 3. Interfaces of the glued buildings -/

/-- **The pairs at the punctures which are not glued.** -/
theorem iface_glued {p : X.Sp 0} (hp : p ∈ X.O) {z z' : (NodedSurface.sigma X.Y).S} (h : X.B.IsIface z z') (h0 : (gluePar p.1).at' z = 0) : (X.glued p hp).data.IsIface (X.pr p z) (X.pr p z') :=
  ((isShape_withAngles X.𝓕.𝔅 (hB := X.hB) p.1.2.2).glue_isIface (X.𝓕.agrees_parO p) (admissible_withAngles (𝔅 := X.𝓕.𝔅) (mem_glueDom hp))).2 ⟨z, z', h, h0, rfl, rfl⟩

/-! ## 4. The map `Θ` on compact parts -/

theorem eventually_rawTo_dom {C V : Set (NodedSurface.sigma X.Y).S} (hC : IsCompact C) (hCn : ∀ q ∈ C, q ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) (hV : IsOpen V) (hCV : C ⊆ V) :
    ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ y ∈ C, ∃ q ∈ V, q ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.2.1) ∧ RawTo S z y q := by
  have : LocallyCompactSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyCompactSpace E2 _
  have hN : IsClosed (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) := (X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts).isClosed
  obtain ⟨K₁, h1, h2, h3⟩ := exists_compact_between hC (hV.inter hN.isOpen_compl) fun q hq => ⟨hCV hq, hCn q hq⟩
  filter_upwards [eventually_rawTo (𝓕 := X.𝓕) S X.v₀ hC (fun q hq h => hCn q hq (Or.inr h)) isOpen_interior h2,
    (continuous_snd.tendsto (τ₀, X.center)).eventually (X.toFam.visible_center (K := K₁) ⟨h1, fun q hq => (h3 hq).2⟩)] with z a1 a2 y hy
  obtain ⟨q, b1, b2⟩ := a1 y hy
  exact ⟨q, (h3 (interior_subset b1)).1, (a2 q (interior_subset b1)).1, b2⟩

/-- `Θ(y) = [q]` whenever `ϑ(y) = [q]`. -/
def IsRaw (S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀) (z : Λ × X.Sp 0) (hp : z.2 ∈ X.O) (Θ : (NodedSurface.sigma X.Y).S → (X.glued z.2 hp).dom.S) : Prop :=
  ∀ y q : (NodedSurface.sigma X.Y).S, RawTo S z y q → Θ y = X.pr z.2 q

/-- **The components of the glued surface which do not meet the image of the pieces are trivial cylinders.** -/
theorem PieceInput.eventually_trivial [CompactSpace Q] : ∃ Z : Set (NodedSurface.sigma X.Y).S, Z.Finite ∧ (∀ y ∈ Z, y ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) ∧ (∀ y ∈ Z, y ∈ ⋃ b, range (𝔛.e b)) ∧
    ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ (hp : z.2 ∈ X.O) (Θ : (NodedSurface.sigma X.Y).S → (X.glued z.2 hp).dom.S), IsRaw S z hp Θ → ∀ t : (X.glued z.2 hp).dom.S, (∀ y ∈ Z, Θ y ∉ connectedComponent t) → (X.glued z.2 hp).data.IsTrivialCyl t := by
  classical
  have hloc : LocallyConnectedSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyConnectedSpace E2 _
  have hN : (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts).Finite := X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts
  -- one point of every component
  have ex : ∀ y : (NodedSurface.sigma X.Y).S, ∃ w ∈ connectedComponent y, w ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := fun y => by
    have := neBot_nhdsNE_surface y
    have h1 : ∀ᶠ w in 𝓝[≠] y, w ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := by
      filter_upwards [nhdsWithin_le_nhds ((hN.subset sdiff_subset : ((X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) \ {y}).Finite).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl), self_mem_nhdsWithin] with w a b h
      exact a ⟨h, b⟩
    obtain ⟨w, a, b⟩ := (h1.and (nhdsWithin_le_nhds (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y))))).exists
    exact ⟨w, b, a⟩
  let f : ConnectedComponents (NodedSurface.sigma X.Y).S → (NodedSurface.sigma X.Y).S := fun κ => (ex κ.out).choose
  have hf1 : ∀ κ, f κ ∈ connectedComponent κ.out := fun κ => (ex κ.out).choose_spec.1
  have hf2 : ∀ κ, f κ ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := fun κ => (ex κ.out).choose_spec.2
  have hfin : Finite (ConnectedComponents (NodedSurface.sigma X.Y).S) := by
    have : DiscreteTopology (ConnectedComponents (NodedSurface.sigma X.Y).S) := inferInstance
    exact finite_of_compact_of_discrete
  let Z : Set (NodedSurface.sigma X.Y).S := {y | y ∈ range f ∧ ¬ X.B.IsTrivialCyl y}
  have hZ : Z.Finite := (finite_range f).subset fun y h => h.1
  have hZN : ∀ y ∈ Z, y ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := by rintro _ ⟨⟨κ, rfl⟩, -⟩; exact hf2 κ
  refine ⟨Z, hZ, hZN, fun y hy => 𝔛.cover y hy.2, ?_⟩
  have key : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ y ∈ Z, ∃ q ∈ connectedComponent y, q ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.2.1) ∧ RawTo S z y q :=
    (hZ.eventually_all).2 fun y hy => (eventually_rawTo_dom (S := S) (isCompact_singleton (x := y)) (by rintro _ rfl; exact hZN _ hy) isOpen_connectedComponent (by rintro _ rfl; exact mem_connectedComponent)).mono fun z h => h y rfl
  filter_upwards [key, (continuous_snd.tendsto (τ₀, X.center)).eventually 𝔛.area] with z a1 a2 hp Θ hΘ t ht
  have hloc' : LocallyConnectedSpace (X.glued z.2 hp).dom.S := ChartedSpace.locallyConnectedSpace E2 _
  have hW' : IsClopen (connectedComponent t) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  obtain ⟨W, hW, hWl⟩ := exists_clopen_lift (hk := X.𝓕.agrees_parO z.2) hW'
  refine (ChartData.trivial_iff_glued hp (a2 hp) hW hW' hWl).2 (fun y hy => ?_) t mem_connectedComponent
  by_contra hyt
  -- the point of the component of `y`
  let κ : ConnectedComponents (NodedSurface.sigma X.Y).S := y
  have hκ : connectedComponent κ.out = connectedComponent y := by
    have : (κ.out : ConnectedComponents (NodedSurface.sigma X.Y).S) = κ := Quotient.out_eq κ
    exact ConnectedComponents.coe_eq_coe.1 this
  have hfc : connectedComponent (f κ) = connectedComponent y := (connectedComponent_eq (hf1 κ)).symm.trans hκ
  have hfZ : f κ ∈ Z := ⟨⟨κ, rfl⟩, fun h => hyt ((BuildingData.isTrivialCyl_congr hfc).1 h)⟩
  obtain ⟨w, b1, b2, b3⟩ := a1 _ hfZ
  refine ht _ hfZ ?_
  rw [hΘ _ _ b3]
  refine (hWl w b2).2 ?_
  exact hW.connectedComponent_subset hy (hfc ▸ b1)

end SFT.Perturbation
