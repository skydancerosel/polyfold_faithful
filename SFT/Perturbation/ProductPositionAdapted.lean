import SFT.Perturbation.ProductPositionCharts

/-!
# Data at a building which are adapted to its pieces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 9.2, 9.3 and 11.2, §18.3.

* `PieceSystem hB 𝒥`: buildings `C b`, `b : 𝒥`, each with one floor and without trivial cylinders, which lie in `B` with disjoint images; every point off the trivial cylinders is in one of the images, and every automorphism of `B` permutes them.
* `PieceSystem.Rel`: two points correspond under an automorphism of `B`, or under an isomorphism of one piece with another one. The classes are finite.
* **`PieceSystem.exists_adapted`**: there are data `D : PreChart δ B hB L R`, with a natural family and arbitrarily small discs, which are adapted to all pieces (`PreChart.IsAdapted`): the anchors, the additional points and the types of the constraints are invariant under `Rel`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- The isomorphisms between two buildings are finitely many. -/
theorem Building.finite_iso [T2Space Q] {k : ℕ} {δ₁ : OrbitsStar H → ℝ} (hk : 3 ≤ k) (hδ : ∀ o, 0 ≤ δ₁ o) (hδ' : ∀ o, δ₁ o < 2 * Real.pi) (α β : Building H k δ₁) : Finite (Building.Iso α β) := by
  rcases isEmpty_or_nonempty (Building.Iso α β) with h | ⟨⟨f₀⟩⟩
  · infer_instance
  · have := Building.finite_aut hk hδ hδ' α
    refine Finite.of_injective (β := Building.Iso α α) (fun g => g.trans f₀.symm) fun g g' h => ?_
    refine Building.Iso.ext (NodedSurface.Iso.ext fun x => ?_)
    have h1 := congrArg (fun q : Building.Iso α α => f₀.φ.φ (q.φ.φ x)) h
    exact (f₀.φ.φ.apply_symm_apply (g.φ.φ x)).symm.trans (h1.trans (f₀.φ.φ.apply_symm_apply (g'.φ.φ x)))

/-- The converse of `bijective_mfderiv_restr`. -/
theorem bijective_mfderiv_of_restr {I I' : Type} [Finite I] [Finite I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (hR : C.IsRestr B e)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Q → V} {y : (NodedSurface.sigma Y').S} (h : Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) (fun x => g (C.u x)) y)) : Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) (fun x => g (B.u x)) (e y)) := by
  obtain ⟨k, k1, k2⟩ := hR.emb.inv y
  have he : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) e y := (hR.emb.smooth y).mdifferentiableAt (by simp)
  have hk : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) k (e y) := k2.mdifferentiableAt (by simp)
  have h1 : (fun x => g (B.u x)) =ᶠ[𝓝 (e y)] (fun x => g (C.u x)) ∘ k := by
    filter_upwards [hR.emb.emb.isOpen_range.mem_nhds ⟨y, rfl⟩]
    rintro _ ⟨y', rfl⟩
    rw [comp_apply, k1, hR.u]
  have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) (fun x => g (C.u x)) (k (e y)) := by rw [k1]; exact mdifferentiableAt_of_mfderiv_injective h.1
  have h7 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) k (e y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e y) = ContinuousLinearMap.id ℝ E2 := by
    rw [← mfderiv_comp y hk he, show k ∘ e = _root_.id from funext k1]
    exact mfderiv_id
  have h8 : Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e y) := bijective_of_comp_eq_id (A := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e y) (G := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) k (e y)) h7
  have h9 : Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) k (e y)) := by
    refine (Bijective.of_comp_iff _ h8).1 ?_
    have h10 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) k (e y)) ∘ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e y) = _root_.id := funext fun v => DFunLike.congr_fun h7 v
    exact h10 ▸ bijective_id
  rw [h1.mfderiv_eq, mfderiv_comp (e y) h2 hk]
  refine Bijective.comp (g := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) (fun x => g (C.u x)) (k (e y))) ?_ h9
  rw [k1]
  exact h

/-- **The pieces of `B`**: buildings `C b` with one floor and without trivial cylinders, embedded in `B` with disjoint images, which cover everything except the trivial cylinders, and which are permuted by the automorphisms of `B`. -/
structure PieceSystem [T2Space Q] {δ : WeightSequence J} {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ) (𝒥 : Type) where
  I' : 𝒥 → Type
  fin : ∀ b, Fintype (I' b)
  Y' : ∀ b, I' b → NodalSurface 0
  C : ∀ b, BuildingData H (NodedSurface.sigma (Y' b))
  hC : ∀ b, (C b).IsBuilding 3 (δ.δ 0).δ
  e : ∀ b, (NodedSurface.sigma (Y' b)).S → (NodedSurface.sigma Y).S
  hR : ∀ b, (C b).IsRestr B (e b)
  i : 𝒥 → Fin (B.top + 1)
  agree : ∀ b, BuildingData.Agree (e b) (C b) B (i b)
  part : ∀ b, B.IsPart (range (e b)) (i b) (i b)
  top : ∀ b, (C b).top = 0
  floor : ∀ b y, B.floor (e b y) = i b
  not_cyl : ∀ b y, ¬ (C b).IsTrivialCyl y ∧ ¬ B.IsTrivialCyl (e b y)
  pair : ∀ b y y', (C b).IsIface y y' → (e b y).1 = (e b y').1
  disj : ∀ b b' y y', e b y = e b' y' → b = b'
  cover : ∀ x, ¬ B.IsTrivialCyl x → ∃ b y, e b y = x
  aut : ∀ (f : Building.Iso (bld hB) (bld hB)) b, ∃ b', ∃ ψ : Building.Iso (bld (hC b)) (bld (hC b')), ∀ y, f.φ.φ (e b y) = e b' (ψ.φ.φ y)

attribute [instance] PieceSystem.fin

namespace PieceSystem

variable [T2Space Q] {δ : WeightSequence J} {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {𝒥 : Type} (𝔓 : PieceSystem hB 𝒥)

/-- **Corresponding points.** -/
def Rel (x y : (NodedSurface.sigma Y).S) : Prop :=
  (∃ f : Building.Iso (bld hB) (bld hB), f.φ.φ x = y) ∨ ∃ b b', ∃ ψ : Building.Iso (bld (𝔓.hC b)) (bld (𝔓.hC b')), ∃ z, 𝔓.e b z = x ∧ 𝔓.e b' (ψ.φ.φ z) = y

theorem rel_refl (x : (NodedSurface.sigma Y).S) : 𝔓.Rel x x := .inl ⟨Building.Iso.refl _, rfl⟩

theorem rel_symm {x y : (NodedSurface.sigma Y).S} (h : 𝔓.Rel x y) : 𝔓.Rel y x := by
  rcases h with ⟨f, rfl⟩ | ⟨b, b', ψ, z, rfl, rfl⟩
  · exact .inl ⟨f.symm, f.φ.φ.symm_apply_apply x⟩
  · exact .inr ⟨b', b, ψ.symm, ψ.φ.φ z, rfl, congrArg (𝔓.e b) (ψ.φ.φ.symm_apply_apply z)⟩

theorem rel_trans {x y w : (NodedSurface.sigma Y).S} (h : 𝔓.Rel x y) (h' : 𝔓.Rel y w) : 𝔓.Rel x w := by
  have key : ∀ (b b' b₁ b₂ : 𝒥) (ψ : Building.Iso (bld (𝔓.hC b)) (bld (𝔓.hC b'))) (ψ' : Building.Iso (bld (𝔓.hC b₁)) (bld (𝔓.hC b₂))) (z) (z'), 𝔓.e b₁ z' = 𝔓.e b' (ψ.φ.φ z) → 𝔓.Rel (𝔓.e b z) (𝔓.e b₂ (ψ'.φ.φ z')) := by
    intro b b' b₁ b₂ ψ ψ' z z' h
    obtain rfl := 𝔓.disj _ _ _ _ h
    obtain rfl := (𝔓.hR b₁).emb.injective h
    exact .inr ⟨b, b₂, ψ.trans ψ', z, rfl, rfl⟩
  rcases h with ⟨f, rfl⟩ | ⟨b, b', ψ, z, rfl, rfl⟩
  · rcases h' with ⟨g, rfl⟩ | ⟨b₁, b₂, ψ', z', h1, rfl⟩
    · exact .inl ⟨f.trans g, rfl⟩
    · obtain ⟨b, ψ, hψ⟩ := 𝔓.aut f.symm b₁
      have h2 : x = 𝔓.e b (ψ.φ.φ z') := by rw [← hψ, h1]; exact (f.φ.φ.symm_apply_apply x).symm
      rw [h2]
      exact .inr ⟨b, b₂, ψ.symm.trans ψ', ψ.φ.φ z', rfl, congrArg (fun q => 𝔓.e b₂ (ψ'.φ.φ q)) (ψ.φ.φ.symm_apply_apply z')⟩
  · rcases h' with ⟨g, rfl⟩ | ⟨b₁, b₂, ψ', z', h1, rfl⟩
    · obtain ⟨b₂, ψ', hψ⟩ := 𝔓.aut g b'
      rw [hψ]
      exact .inr ⟨b, b₂, ψ.trans ψ', z, rfl, rfl⟩
    · exact key _ _ _ _ _ _ _ _ h1

theorem finite_rel [Finite 𝒥] (x : (NodedSurface.sigma Y).S) : {y | 𝔓.Rel x y}.Finite := by
  have h0 := fun o => ((δ.δ 0).pos o).le
  have := Building.finite_aut le_rfl h0 (δ.δ 0).lt (bld hB)
  have h2 := fun b b' => Building.finite_iso le_rfl h0 (δ.δ 0).lt (bld (𝔓.hC b)) (bld (𝔓.hC b'))
  refine ((finite_range fun f : Building.Iso (bld hB) (bld hB) => f.φ.φ x).union (finite_iUnion fun b => finite_iUnion fun b' => finite_iUnion fun ψ : Building.Iso (bld (𝔓.hC b)) (bld (𝔓.hC b')) =>
    ((finite_singleton x).preimage (𝔓.hR b).emb.injective.injOn).image fun z => 𝔓.e b' (ψ.φ.φ z))).subset ?_
  rintro y (⟨f, rfl⟩ | ⟨b, b', ψ, z, h, rfl⟩)
  · exact .inl ⟨f, rfl⟩
  · exact .inr (mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨b', mem_iUnion.2 ⟨ψ, z, h, rfl⟩⟩⟩)

/-! ## 2. What corresponding points have in common -/

theorem isTrivialCyl_iff {x y : (NodedSurface.sigma Y).S} (h : 𝔓.Rel x y) : B.IsTrivialCyl y ↔ B.IsTrivialCyl x := by
  rcases h with ⟨f, rfl⟩ | ⟨b, b', ψ, z, rfl, rfl⟩
  · exact f.isTrivialCyl le_rfl (δ.δ 0).pos (δ.δ 0).lt x
  · exact iff_of_false (𝔓.not_cyl _ _).2 (𝔓.not_cyl _ _).2

theorem special_iff {x y : (NodedSurface.sigma Y).S} (h : 𝔓.Rel x y) : y ∈ B.special ↔ x ∈ B.special := by
  have key : ∀ {X X' : NodedSurface} {C : BuildingData H X} {C' : BuildingData H X'} {hC : C.IsBuilding 3 (δ.δ 0).δ} {hC' : C'.IsBuilding 3 (δ.δ 0).δ} (f : Building.Iso (⟨X, C, hC⟩ : Building H 3 (δ.δ 0).δ) (⟨X', C', hC'⟩ : Building H 3 (δ.δ 0).δ)) (z : X.S), f.φ.φ z ∈ C'.special ↔ z ∈ C.special := by
    intro X X' C C' hC hC' f z
    have h2 := f.rel.special
    rw [BuildingData.special_pull] at h2
    exact (Set.ext_iff.1 h2 z)
  rcases h with ⟨f, rfl⟩ | ⟨b, b', ψ, z, rfl, rfl⟩
  · exact key f x
  · exact ((𝔓.hR b').special _).trans ((key ψ z).trans ((𝔓.hR b).special z).symm)

theorem u_eq {x y : (NodedSurface.sigma Y).S} (h : 𝔓.Rel x y) (hx : x ∉ B.punct) : B.u y = B.u x := by
  rcases h with ⟨f, rfl⟩ | ⟨b, b', ψ, z, rfl, rfl⟩
  · exact f.comm_u x hx
  · rw [← (𝔓.hR b').u, ← (𝔓.hR b).u]
    exact ψ.comm_u z fun h => hx (((𝔓.hR b).punct z).2 h)

/-- The conditions on a type are the same at corresponding points. -/
theorem constraintAt {N : ℕ} {A : Anchors B} {φ : Q → RN N} {ℛ : RN N → RN N} {T : ConstraintType (E := E) φ ℛ} {x y : (NodedSurface.sigma Y).S} (h : 𝔓.Rel x y) (hx : x ∉ B.punct) (hT : ConstraintAt A hB T x) : ConstraintAt A hB T y := by
  have hu := 𝔓.u_eq h hx
  rcases h with ⟨f, rfl⟩ | ⟨b, b', ψ, z, rfl, rfl⟩
  · exact hT.iso hx f
  refine ⟨hT.center.trans hu.symm, fun hl => ⟨(𝔓.not_cyl _ _).2, ?_⟩, fun r hr => absurd (hT.second r hr).1 (𝔓.not_cyl _ _).2⟩
  have hz : z ∉ (𝔓.C b).punct := fun h => hx (((𝔓.hR b).punct z).2 h)
  have h1 := bijective_mfderiv_restr (𝔓.hR b) (g := fun q => T.H.h q) (hT.first hl).2
  refine bijective_mfderiv_of_restr (𝔓.hR b') (g := fun q => T.H.h q) ?_
  have hev : ∀ᶠ y in 𝓝 (ψ.φ.φ z), (𝔓.C b').u y = (𝔓.C b).u (ψ.symm.φ.φ y) := by
    have h2 : ψ.symm.φ.φ (ψ.φ.φ z) = z := ψ.φ.φ.symm_apply_apply z
    have h3 : ContinuousAt ψ.symm.φ.φ (ψ.φ.φ z) := ψ.symm.φ.φ.continuous.continuousAt
    filter_upwards [h3.eventually ((𝔓.hC b).finite_punct.isClosed.isOpen_compl.mem_nhds (h2.symm ▸ hz))] with y hy
    exact ((ψ.symm.comm_u y fun h => hy (((ψ.symm.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt).mem_punct y).1 h))).symm
  rw [Filter.EventuallyEq.mfderiv_eq (hev.mono fun y hy => congrArg T.H.h hy)]
  refine bijective_mfderiv_comp_iso ψ.symm.φ (x := ψ.φ.φ z) (g := fun x => T.H.h ((𝔓.C b).u x)) ?_
  rw [show ψ.symm.φ.φ (ψ.φ.φ z) = z from ψ.φ.φ.symm_apply_apply z]
  exact h1

/-- **Types which are invariant.** -/
theorem exists_types {N : ℕ} (A : Anchors B) {φ : Q → RN N} {ℛ : RN N → RN N} [Nonempty (ConstraintType (E := E) φ ℛ)] : ∃ type : (NodedSurface.sigma Y).S → ConstraintType (E := E) φ ℛ,
    (∀ x y, 𝔓.Rel x y → type y = type x) ∧ ∀ z ∉ B.special, (∃ D : ConstraintType (E := E) φ ℛ, ConstraintAt A hB D z) → ConstraintAt A hB (type z) z := by
  classical
  let s : Setoid (NodedSurface.sigma Y).S := ⟨𝔓.Rel, 𝔓.rel_refl, 𝔓.rel_symm, 𝔓.rel_trans⟩
  let D : (NodedSurface.sigma Y).S → ConstraintType (E := E) φ ℛ := fun z => if h : ∃ D : ConstraintType (E := E) φ ℛ, ConstraintAt A hB D z then h.choose else Classical.arbitrary _
  refine ⟨fun z => D (Quotient.mk s z).out, fun x y h => congrArg (fun q => D (Quotient.out q)) (Quotient.sound (s := s) (s.symm h)), fun z hz hD => ?_⟩
  have h0 : 𝔓.Rel (Quotient.mk s z).out z := Quotient.mk_out (s := s) z
  set w := (Quotient.mk s z).out
  have hw : w ∉ B.punct := fun h => hz ((𝔓.special_iff h0).2 (BuildingData.punct_subset_special h))
  have h1 : ∃ D : ConstraintType (E := E) φ ℛ, ConstraintAt A hB D w := hD.imp fun D' hD' => 𝔓.constraintAt (𝔓.rel_symm h0) (fun h => hz (BuildingData.punct_subset_special h)) hD'
  have h2 : ConstraintAt A hB (D w) w := by
    change ConstraintAt A hB (if h : _ then _ else _) w
    rw [dif_pos h1]; exact h1.choose_spec
  exact 𝔓.constraintAt h0 hw h2

/-! ## 3. Adapted data -/

theorem isVisible {x y : (NodedSurface.sigma Y).S} (h : 𝔓.Rel x y) (hx : x ∉ B.special) (h1 : B.u x ∉ B.circles ∧ B.u x ∉ B.u '' B.special) : B.u y ∉ B.circles ∧ B.u y ∉ B.u '' B.special := by
  rw [𝔓.u_eq h fun h => hx (BuildingData.punct_subset_special h)]; exact h1

/-- **Adapted data exist**, with a natural family and small discs. -/
theorem exists_adapted [CompactSpace Q] [Finite 𝒥] {U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S} (hU : ∀ z, U z ∈ 𝓝 z) :
    ∃ (N : ℕ) (L : BaseLoops B N) (R : TargetProj L) (D : PreChart δ B hB L R) (ρ : ℝ), D.𝓕.IsNat ρ ∧ (∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (D.𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ U z) ∧
      ∀ b, D.IsAdapted (𝔓.hC b) (𝔓.e b) (𝔓.i b) := by
  classical
  obtain ⟨N, L, hL⟩ := exists_baseLoops_orbit hB
  obtain ⟨R⟩ := nonempty_targetProj L
  have hφ : IsProperEmbedding E L.emb := IsProperEmbedding.of_compactSpace L.smooth L.embedding.injective L.immersion
  -- anchors
  have h1 : ∀ b, ∃ y, y ∉ (𝔓.C b).special := fun b => by
    obtain ⟨y₀, -⟩ := (𝔓.hC b).nontrivial 0 (Nat.zero_le _)
    have := (NodedSurface.sigma (𝔓.Y' b)).neBot_nhdsNE y₀
    exact ((infinite_of_mem_nhds y₀ univ_mem).sdiff (𝔓.hC b).finite_special).nonempty.imp fun y hy => hy.2
  choose y₀ hy₀ using h1
  have hf : ∀ i : Fin (B.top + 1), {x | B.floor x = i ∧ ∃ b, 𝔓.Rel (𝔓.e b (y₀ b)) x}.Finite := fun i =>
    (finite_iUnion fun b => 𝔓.finite_rel (𝔓.e b (y₀ b))).subset fun x hx => mem_iUnion.2 hx.2
  have hAs : ∀ {x b}, 𝔓.Rel (𝔓.e b (y₀ b)) x → ¬ B.IsTrivialCyl x ∧ x ∉ B.special := fun {x b} h =>
    ⟨fun h2 => (𝔓.not_cyl b (y₀ b)).2 ((𝔓.isTrivialCyl_iff h).1 h2), fun h2 => hy₀ b (((𝔓.hR b).special _).1 ((𝔓.special_iff h).1 h2))⟩
  let A : Anchors B :=
    { Υ := fun i => (hf i).toFinset
      nonempty := fun i => by
        obtain ⟨x, hx, hnt⟩ := hB.nontrivial i (Nat.lt_succ_iff.1 i.2)
        obtain ⟨b, y, rfl⟩ := 𝔓.cover x hnt
        exact ⟨𝔓.e b (y₀ b), (hf i).mem_toFinset.2 ⟨(𝔓.floor b _).trans ((𝔓.floor b y).symm.trans hx), b, 𝔓.rel_refl _⟩⟩
      floor := fun i x hx => ((hf i).mem_toFinset.1 hx).1
      off := fun i x hx h => (hAs ((hf i).mem_toFinset.1 hx).2.choose_spec).2 (BuildingData.punct_subset_special h) }
  have hAm : ∀ i x, x ∈ A.Υ i ↔ B.floor x = i ∧ ∃ b, 𝔓.Rel (𝔓.e b (y₀ b)) x := fun i x => (hf i).mem_toFinset
  have hA2 : ∀ i, ∀ x ∈ A.Υ i, ¬ B.IsTrivialCyl x ∧ x ∉ B.special := fun i x hx => hAs ((hAm i x).1 hx).2.choose_spec
  have hAr : ∀ {x y}, 𝔓.Rel x y → (∃ i, x ∈ A.Υ i) → ∃ i, y ∈ A.Υ i := fun {x y} h ⟨i, hi⟩ => by
    obtain ⟨-, b, hb⟩ := (hAm i x).1 hi
    exact ⟨⟨B.floor y, Nat.lt_succ_of_le (hB.floor_le y)⟩, (hAm _ _).2 ⟨rfl, b, 𝔓.rel_trans hb h⟩⟩
  -- points
  obtain ⟨P₀, hP₀, hst⟩ := hB.exists_stabilizing le_rfl (δ.δ 0).pos (F := ⋃ i, (A.Υ i : Set (NodedSurface.sigma Y).S)) (finite_iUnion fun i => (A.Υ i).finite_toSet)
  have hs₀ : ∀ z ∈ P₀, z ∉ B.special := fun z hz => (hP₀ z hz).2.elim (fun h => h.not_special) fun h => h.not_special
  have hPf : {x | ∃ z ∈ P₀, 𝔓.Rel z x}.Finite := (P₀.finite_toSet.biUnion fun z _ => 𝔓.finite_rel z).subset fun x ⟨z, hz, h⟩ => mem_iUnion₂.2 ⟨z, hz, h⟩
  let P : Finset (NodedSurface.sigma Y).S := hPf.toFinset
  have hPm : ∀ x, x ∈ P ↔ ∃ z ∈ P₀, 𝔓.Rel z x := fun x => hPf.mem_toFinset
  have hPr : ∀ {x y}, 𝔓.Rel x y → x ∈ P → y ∈ P := fun {x y} h hx => by
    obtain ⟨z, hz, h2⟩ := (hPm x).1 hx
    exact (hPm y).2 ⟨z, hz, 𝔓.rel_trans h2 h⟩
  have hsub : (P₀ : Set (NodedSurface.sigma Y).S) ⊆ P := fun z hz => (hPm z).2 ⟨z, hz, 𝔓.rel_refl z⟩
  have hPs : ∀ z ∈ P, z ∉ B.special := fun z hz h => by
    obtain ⟨w, hw, h2⟩ := (hPm z).1 hz
    exact hs₀ w hw ((𝔓.special_iff h2).1 h)
  have hPA : ∀ z ∈ P, ∀ i, z ∉ A.Υ i := fun z hz i h => by
    obtain ⟨w, hw, h2⟩ := (hPm z).1 hz
    exact (hP₀ w hw).1 (mem_iUnion.2 (hAr (𝔓.rel_symm h2) ⟨i, h⟩))
  -- types
  obtain ⟨x₀, -⟩ := hB.nontrivial 0 (Nat.zero_le _)
  have hne : Nonempty (ConstraintType (E := E) L.emb R.toFun) := nonempty_constraintType H (B.u x₀) hφ R.smooth R.isOpen_nhd R.range_subset R.apply_emb R.mem_range
  obtain ⟨type, ht1, ht2⟩ := 𝔓.exists_types A (φ := L.emb) (ℛ := R.toFun)
  have hD : ∀ z ∈ P₀, ∃ D : ConstraintType (E := E) L.emb R.toFun, ConstraintAt A hB D z := fun z hz => by
    rcases (hP₀ z hz).2 with h | h
    · obtain ⟨T, hT, hb⟩ := h.transversal
      obtain ⟨C⟩ := exists_sliceChart hφ R.smooth R.isOpen_nhd R.range_subset R.apply_emb R.mem_range T
      exact ⟨.ofFirst T C, hT, fun _ => ⟨h.not_cyl, hb⟩, fun r hr => absurd hr (by simp [ConstraintType.ofFirst])⟩
    · obtain ⟨T, hT, hb⟩ := h.transversal
      obtain ⟨C⟩ := exists_sliceChart hφ R.smooth R.isOpen_nhd R.range_subset R.apply_emb R.mem_range T
      exact ⟨.ofSecond T C (B.a z - anchorMean A (flo hB z) (flo hB z).2), hT, fun hl => absurd hl (by simp [ConstraintType.ofSecond]),
        fun r hr => ⟨h.cyl, Option.some.inj hr, hb⟩⟩
  have hat : ∀ z ∈ P, ConstraintAt A hB (type z) z := fun z hz => by
    obtain ⟨w, hw, h2⟩ := (hPm z).1 hz
    rw [ht1 w z h2]
    exact 𝔓.constraintAt h2 (fun h => hs₀ w hw (BuildingData.punct_subset_special h)) (ht2 w (hs₀ w hw) (hD w hw))
  -- the family
  have hst' : ∀ x, ¬ (NodedSurface.sigma Y).IsUnstableFor (B.special ∪ (P : Set (NodedSurface.sigma Y).S)) x := fun x hx =>
    hst x (hx.anti (union_subset_union_right _ hsub) (hB.finite_special.union P.finite_toSet))
  have h5 := hasStableComponents_sigma (subset_union_right.trans subset_union_left) hst'
  obtain ⟨𝓕, ρ, hsp, hsm⟩ := exists_nat_buildingFamily hB P.finite_toSet (disjoint_left.2 fun z hz => hPs z hz) h5 (F := ⋃ i, (A.Υ i : Set (NodedSurface.sigma Y).S)) (finite_iUnion fun i => (A.Υ i).finite_toSet) hU
  obtain ⟨v₀, hv₀⟩ := exists_center 𝓕.𝔅 L hB
  have hinv : ∀ (f : Building.Iso (bld hB) (bld hB)) (S : Set (NodedSurface.sigma Y).S), S.Finite → (∀ y ∈ S, f.φ.φ y ∈ S) → f.φ.φ '' S = S := fun f S hS h =>
    Set.eq_of_subset_of_ncard_le (image_subset_iff.2 h) (ncard_image_of_injective _ f.φ.φ.injective).ge hS
  have hAi : ∀ (f : Building.Iso (bld hB) (bld hB)) i, f.φ.φ '' (A.Υ i : Set (NodedSurface.sigma Y).S) = A.Υ i := fun f i => hinv f _ (A.Υ i).finite_toSet fun y hy => by
    obtain ⟨h2, b, h3⟩ := (hAm i y).1 hy
    exact (hAm i _).2 ⟨(f.floor y).trans h2, b, 𝔓.rel_trans h3 (.inl ⟨f, rfl⟩)⟩
  obtain ⟨K, k1, k2, -, k4, k5, k6⟩ := exists_constraints hB 𝓕.𝔅 L A hAi P (fun f z hz => hPr (.inl ⟨f, rfl⟩) hz)
    (fun z hz x hx => 𝓕.notMem_disc hx (Or.inr hz) (hPs z hz)) hPA type (fun f z _ => ht1 _ _ (.inl ⟨f, rfl⟩)) hat (U := fun _ => univ) (fun _ _ => univ_mem) hv₀
  have hPi : ∀ f : Building.Iso (bld hB) (bld hB), f.φ.φ '' (P : Set (NodedSurface.sigma Y).S) = P := fun f => hinv f _ P.finite_toSet fun y hy => hPr (.inl ⟨f, rfl⟩) hy
  have hKP : (K.pts : Set (NodedSurface.sigma Y).S) = P := by rw [k1]
  refine ⟨N, L, R, {
      A := A, P := P, 𝓕 := 𝓕, K := K, v₀ := v₀, h₀ := hv₀, split := hsp.split, pts_eq := hKP, hP := hPi, hL := hL, anchor_spec := hA2, stable := h5,
      con := fun z hz => ?_, hK := k4, center_dom := k5, center_kap := k6 }, ρ, hsp, hsm, fun b => ⟨𝔓.top b, 𝔓.floor b, 𝔓.not_cyl b, 𝔓.pair b, ⟨y₀ b, ?_⟩, fun f y hy => ?_, fun f y hy => ?_, fun f y hy => ?_⟩⟩
  · rw [k1] at hz
    refine ⟨hPs z hz, hPA z hz, by rw [k2]; exact hat z hz, fun hl => ?_⟩
    rw [k2] at hl
    obtain ⟨w, hw, h2⟩ := (hPm z).1 hz
    have hnc : ¬ B.IsTrivialCyl w := fun h => ((hat z hz).first hl).1 ((𝔓.isTrivialCyl_iff h2).2 h)
    have hv := (hP₀ w hw).2.resolve_right fun h => hnc h.cyl
    exact 𝔓.isVisible h2 (hs₀ w hw) ⟨hv.off_circles, hv.off_values⟩
  · exact (hAm _ _).2 ⟨𝔓.floor b _, b, 𝔓.rel_refl _⟩
  · obtain ⟨-, b', h3⟩ := (hAm _ _).1 hy
    exact (hAm _ _).2 ⟨𝔓.floor b _, b', 𝔓.rel_trans h3 (.inr ⟨b, b, f, y, rfl, rfl⟩)⟩
  · exact hPr (.inr ⟨b, b, f, y, rfl, rfl⟩) hy
  · change K.type _ = K.type _
    rw [k2]; exact ht1 _ _ (.inr ⟨b, b, f, y, rfl, rfl⟩)

end PieceSystem

end SFT
