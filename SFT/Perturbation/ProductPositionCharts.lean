import SFT.Building.NaturalCharts
import SFT.Building.RestrictTransition

/-!
# Charts with a given family of domains

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.4, 9.2, 9.3 and 11.2, §18.3.

* `PreChart δ B hB L R`: for loops `L` and a retraction `R`, anchors, additional points, a family of domains with split deformations, invariant constraints and a centre, for a building `B` on `⨆ Y`; `PreChart.Dom`: a neighbourhood `U` as in `ChartData`, `PreChart.chart`: the data of a chart.
* **`PreChart.exists_dom`**, **`PreChart.Dom.exists_full`**: if the discs are small enough, then there are neighbourhoods, and arbitrarily small ones for which the chart is full. In `ChartData.lean` and `NaturalCharts.lean` the family is chosen in the proof; here it is given, so that it can be the restriction of another one.
* `PreChart.IsAdapted`: the anchors, points and types on a part of `B` are invariant under the automorphisms of the part; **`PreChart.exists_restr`**: then there are data `D'` for the part, with the restricted loops, whose family, points, anchors and types are the restrictions of those of `D` (`PreChart.IsRestr`).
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

/-- **The data of a chart at a building, apart from the neighbourhood `U`** and the germs which move the points. The family has split deformations. -/
structure PreChart [T2Space Q] (δ : WeightSequence J) {I : Type} [Fintype I] {Y : I → NodalSurface 0} (B : BuildingData H (NodedSurface.sigma Y)) (hB : B.IsBuilding 3 (δ.δ 0).δ) {N : ℕ} (L : BaseLoops B N) (R : TargetProj L) where
  A : Anchors B
  P : Set (NodedSurface.sigma Y).S
  𝓕 : BuildingFamily B P (⋃ i, A.Υ i)
  K : Constraints (E := E) 𝓕.𝔅 A L.emb R.toFun
  v₀ : (ZSp δ hB N) 0
  h₀ : IsCenter 𝓕.𝔅 L v₀
  split : ∀ c, IsSplit (𝓕.S.G c).𝔡
  pts_eq : (K.pts : Set (NodedSurface.sigma Y).S) = P
  hP : ∀ f : Building.Iso (bld hB) (bld hB), f.φ.φ '' P = P
  hL : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z'
  anchor_spec : ∀ i, ∀ x ∈ A.Υ i, ¬ B.IsTrivialCyl x ∧ x ∉ B.special
  stable : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)
  con : ∀ z ∈ K.pts, z ∉ B.special ∧ (∀ i, z ∉ A.Υ i) ∧ ConstraintAt A hB (K.type z) z ∧
    ((K.type z).lev = none → B.u z ∉ B.circles ∧ B.u z ∉ B.u '' B.special)
  hK : ∀ f : Building.Iso (bld hB) (bld hB), K.IsInv f.φ
  center_dom : v₀ ∈ K.dom L hB
  center_kap : K.kap L hB v₀ = v₀

namespace PreChart

variable [T2Space Q] {δ : WeightSequence J} {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} (D : PreChart δ B hB L R) {β : ℝ → ℝ}

/-- The germs which move the additional points, and the neighbourhood `U` of the centre. -/
structure Dom (hβ : IsCutoff β) where
  g : ∀ c, MovingGerm (D.𝓕.T.F c)
  U : Set ((D.𝓕.PSp N hB) 0)
  isOpen_U : IsOpen U
  center_mem_U : D.𝓕.pZero N hB D.v₀ ∈ U
  invariant_U : D.𝓕.IsInvariant D.h₀ D.hP U
  near : D.𝓕.IsNear hβ R D.K D.v₀ U
  good : ∀ p ∈ U, D.𝓕.GoodAt D.K β g p
  building : ∀ p ∈ U, (∀ m, 0 ≤ p.1.1 m) → tgt hβ D.𝓕.𝔅 R hB p.1 = p.1 → (glueBuilding β D.𝓕.𝔅 L (D.𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ

/-- **The chart data** with the given loops, anchors, points, family, constraints and centre. -/
def chart {hβ : IsCutoff β} (S : D.Dom hβ) : ChartData δ where
  I := I
  Y := Y
  B := B
  hB := hB
  N := N
  L := L
  R := R
  A := D.A
  P := D.P
  𝓕 := D.𝓕
  K := D.K
  v₀ := D.v₀
  h₀ := D.h₀
  pts_eq := D.pts_eq
  hP := D.hP
  hL := D.hL
  anchor_spec := D.anchor_spec
  stable := D.stable
  con := D.con
  hK := D.hK
  center_dom := D.center_dom
  center_kap := D.center_kap
  β := β
  hβ := hβ
  g := S.g
  U := S.U
  isOpen_U := S.isOpen_U
  center_mem_U := S.center_mem_U
  invariant_U := S.invariant_U
  near := S.near
  good := S.good
  building := S.building

variable (hB) in
/-- **Neighbourhoods exist**, if the discs are small enough: they lie in neighbourhoods `V z` which depend on the building only. -/
theorem exists_dom [CompactSpace Q] : ∃ V : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S, (∀ z, V z ∈ 𝓝 z) ∧
    ∀ {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} (D : PreChart δ B hB L R), (∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (D.𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z) → ∀ {β : ℝ → ℝ} (hβ : IsCutoff β), Nonempty (D.Dom hβ) := by
  obtain ⟨V, hV, hbd⟩ := exists_isBuilding_model hB
  refine ⟨V, hV, fun {N L R} D hsm β hβ => ?_⟩
  let g : ∀ c, MovingGerm (D.𝓕.T.F c) := D.𝓕.T.movingGerm
  have hPf : D.P.Finite := D.pts_eq ▸ D.K.pts.finite_toSet
  have hPc : ∀ z ∈ D.P, z ∈ D.K.pts := fun z hz => Finset.mem_coe.1 (D.pts_eq.symm.subset hz)
  have hfin : ∀ c, Finite (markedPieces B D.P c).marks := fun c => (admissible_markedPieces hB hPf (disjoint_left.2 fun z hz => (D.con z (hPc z hz)).1) c).finite
  let _ : ∀ c, Fintype (markedPieces B D.P c).marks := fun c => Fintype.ofFinite _
  obtain ⟨D'⟩ := D.𝓕.nonempty_goodData D.K β g D.h₀ D.hP (mem_univ _) (fun _ _ _ => mem_univ _) (D.𝓕.eventually_goodAt D.K g hβ (D.𝓕.anchor_notMem_union hB fun i x hx => (D.anchor_spec i x hx).2) D.split
    (fun z hz => (D.con z hz).2.2.1) (fun i υ hυ => (D.anchor_spec i υ hυ).1) D.h₀)
  have hD : D'.O ∈ 𝓝 (D.𝓕.pZero N hB D.v₀) := by
    obtain ⟨V', h6, h7⟩ := D'.isOpen
    rw [univ_inter] at h7
    exact h7 ▸ h6.mem_nhds (h7 ▸ D'.mem)
  obtain ⟨U, u1, u2, u3, u4, u5⟩ := D.𝓕.exists_isNear hβ R (K := D.K) D.h₀ D.hP D.center_dom (inter_mem hD (hbd D.𝓕 hsm L R hβ D.h₀))
  have key : ∀ (p : (D.𝓕.PSp N hB) 0) (o o' : D.𝓕.T.Par), o = o' → (glueBuilding β D.𝓕.𝔅 L (D.𝓕.agrees_nodal o) p.1).IsBuilding 3 (δ.δ 0).δ → (glueBuilding β D.𝓕.𝔅 L (D.𝓕.agrees_nodal o') p.1).IsBuilding 3 (δ.δ 0).δ := by
    rintro p o _ rfl h; exact h
  refine ⟨⟨g, U, u2, u3, u4, u5, fun p hp => D'.good p (u1 hp).1, fun p hp hr ht => ?_⟩⟩
  obtain ⟨b1, b2⟩ := (u1 hp).2 hr
  exact key p _ _ (funext fun c => (optO_eq _ (b1 c)).symm) (b2 ht)

/-- **Smaller neighbourhoods**: in every neighbourhood of the centre, and such that the chart is full. -/
theorem Dom.exists_full [CompactSpace Q] {hβ : IsCutoff β} {D : PreChart δ B hB L R} (S : D.Dom hβ) {W : Set ((D.𝓕.PSp N hB) 0)} (hW : W ∈ 𝓝 (D.𝓕.pZero N hB D.v₀)) : ∃ S' : D.Dom hβ, S'.U ⊆ W ∧ (D.chart S').IsFull := by
  obtain ⟨U, h1, h2, h3, h4, h5, -, h6⟩ := (D.chart S).exists_isFull hW
  exact ⟨⟨S.g, U, h1, h2, h3, fun p hp => S.near p (h4 hp), fun p hp => S.good p (h4 hp), fun p hp => S.building p (h4 hp)⟩, h5, h6⟩

end PreChart

/-! ## 2. The restriction to a part -/

section Restrict

variable [T2Space Q] {δ : WeightSequence J} {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {hC : C.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}

/-- The retraction for the loops `L ∘ e`; the embedding of `Q` is the same. -/
def TargetProj.restr (R : TargetProj L) (hL : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z') (hR : C.IsRestr B e) (hC : C.IsBuilding 3 (δ.δ 0).δ) : TargetProj (L.restr hL hR hC) where
  toFun := R.toFun
  nhd := R.nhd
  smooth := R.smooth
  isOpen_nhd := R.isOpen_nhd
  range_subset := R.range_subset
  apply_emb := R.apply_emb
  mem_range := R.mem_range

/-- **The data `D` of `B` are adapted to the part `C`**, a building with one floor and without trivial cylinders which lies in the floor `i` of `B`: there are anchors on the part, and the additional points, the anchors and the types on the part are invariant under the automorphisms of `C`. -/
structure PreChart.IsAdapted (D : PreChart δ B hB L R) (hC : C.IsBuilding 3 (δ.δ 0).δ) (e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (i : Fin (B.top + 1)) : Prop where
  top : C.top = 0
  floor : ∀ y, B.floor (e y) = i
  not_cyl : ∀ y, ¬ C.IsTrivialCyl y ∧ ¬ B.IsTrivialCyl (e y)
  pair : ∀ y y', C.IsIface y y' → (e y).1 = (e y').1
  anchor : ∃ y, e y ∈ D.A.Υ i
  inv_anchor : ∀ f : Building.Iso (bld hC) (bld hC), ∀ y, e y ∈ D.A.Υ i → e (f.φ.φ y) ∈ D.A.Υ i
  inv_pts : ∀ f : Building.Iso (bld hC) (bld hC), ∀ y, e y ∈ D.P → e (f.φ.φ y) ∈ D.P
  inv_type : ∀ f : Building.Iso (bld hC) (bld hC), ∀ y, e y ∈ D.P → D.K.type (e (f.φ.φ y)) = D.K.type (e y)

/-- **The restriction `λ` of the deformation parameters** along the embeddings `𝔭`: in the coordinates `q` of `H¹` of the pieces of `B` it is the restriction in `H¹`; for small `v` the embeddings are holomorphic from `j'(λ v)` to `j(v)`. -/
structure DefRestr {P F : Set (NodedSurface.sigma Y).S} {P' F' : Set (NodedSurface.sigma Y').S} {𝓕 : BuildingFamily B P F} {𝓕' : BuildingFamily C P' F'} (q : ∀ c, (𝓕.S.G c).𝔡.E ≃ₗ[ℂ] (markedPieces B P c).H1) (𝔭 : PieceEmbs e) (lam : 𝓕.DefPar →L[ℂ] 𝓕'.DefPar) : Prop where
  coh : ∀ c', ∃ (hZ : MapsTo (𝔭.f c').f (markedPieces C P' c').Z (markedPieces B P (𝔭.κ c')).Z) (q' : (𝓕'.S.G c').𝔡.E ≃ₗ[ℂ] (markedPieces C P' c').H1), ∀ v, q' (lam v c') = (𝔭.f c').pullH hZ (q _ (v (𝔭.κ c')))
  dom : ∀ᶠ v in 𝓝 (0 : 𝓕.DefPar), (∀ c, v c ∈ (𝓕.S.G c).𝔡.V) ∧ ∀ c', lam v c' ∈ (𝓕'.S.G c').𝔡.V
  hol : ∀ v : 𝓕.DefPar, (∀ c, v c ∈ (𝓕.S.G c).𝔡.V) → (∀ c', lam v c' ∈ (𝓕'.S.G c').𝔡.V) → ∀ c' y w,
    tf (𝔭.f c').f y (((𝓕'.S.G c').𝔡.j (lam v c')).J y w) = ((𝓕.S.G (𝔭.κ c')).𝔡.j (v (𝔭.κ c'))).J ((𝔭.f c').f y) (tf (𝔭.f c').f y w)

/-- It exists, for natural families; `q` are the coordinates of `H¹` of the family of `B`. -/
theorem exists_defRestr {P F : Set (NodedSurface.sigma Y).S} {F' : Set (NodedSurface.sigma Y').S} {𝓕 : BuildingFamily B P F} {𝓕' : BuildingFamily C (e ⁻¹' P) F'} (h : ∀ c, IsNatural (𝓕.S.G c).𝔡) (h' : ∀ c', IsNatural (𝓕'.S.G c').𝔡) (hR : C.IsRestr B e) (𝔭 : PieceEmbs e) :
    ∃ lam : 𝓕.DefPar →L[ℂ] 𝓕'.DefPar, DefRestr (fun c => (h c).choose) 𝔭 lam := by
  let q := fun c => (h c).choose
  let q' := fun c' => (h' c').choose
  have hZ : ∀ c', MapsTo (𝔭.f c').f (markedPieces C (e ⁻¹' P) c').Z (markedPieces B P (𝔭.κ c')).Z := fun c' _ hx => (𝔭.preimage_Z hR c').superset hx
  let lam : 𝓕.DefPar →L[ℂ] 𝓕'.DefPar := ContinuousLinearMap.pi fun c' => (resE (q _) (q' c') (𝔭.f c') (hZ c')).comp (ContinuousLinearMap.proj (𝔭.κ c'))
  have hl0 : ∀ c', (⇑lam) 0 c' = 0 := fun c' => congrFun (map_zero lam) c'
  refine ⟨lam, fun c' => ⟨hZ c', q' c', fun v => resE_spec _ _ _ _ _⟩, ?_, fun v hv hv' c' y w => ?_⟩
  · refine (eventually_all.2 fun c => (continuous_apply c).continuousAt.eventually ((𝓕.S.G c).𝔡.isOpen_V.mem_nhds (𝓕.S.G c).𝔡.zero_mem)).and (eventually_all.2 fun c' => ?_)
    exact ((continuous_apply c').comp lam.continuous).continuousAt.eventually ((𝓕'.S.G c').𝔡.isOpen_V.mem_nhds ((congrArg (· ∈ (𝓕'.S.G c').𝔡.V) (hl0 c')).mpr (𝓕'.S.G c').𝔡.zero_mem))
  · obtain ⟨g1, e1⟩ := (h (𝔭.κ c')).choose_spec _ (hv (𝔭.κ c'))
    obtain ⟨g2, e2⟩ := (h' c').choose_spec _ (hv' c')
    rw [e1, e2]
    exact famJ_pull (𝔭.f c') (natT_pull (𝔭.preimage_Z hR c') (hZ c') _) g1 y w

/-- **The data `D'` of the part are the restriction of `D`.** -/
structure PreChart.IsRestr (D : PreChart δ B hB L R) (hR : C.IsRestr B e) (hL : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z') (D' : PreChart δ C hC (L.restr hL hR hC) (R.restr hL hR hC)) (i : Fin (B.top + 1)) : Prop where
  disc : DiscRestr D'.𝓕.𝔅 D.𝓕.𝔅 e
  natural : ∀ c, IsNatural (D'.𝓕.S.G c).𝔡
  pts : D'.P = e ⁻¹' D.P
  anchor : ∀ j y, y ∈ D'.A.Υ j ↔ e y ∈ D.A.Υ i
  type : ∀ y, D'.K.type y = D.K.type (e y)
  center : D'.v₀ = hR.resZ hC hB 0 D.v₀
  par : ∃ (h : ∀ c, IsNatural (D.𝓕.S.G c).𝔡) (𝔭 : PieceEmbs e) (lam : D.𝓕.DefPar →L[ℂ] D'.𝓕.DefPar), DefRestr (fun c => (h c).choose) 𝔭 lam

/-- An endomorphism of the plane with a left inverse is bijective. -/
theorem bijective_of_comp_eq_id {A G : E2 →L[ℝ] E2} (h : G.comp A = ContinuousLinearMap.id ℝ E2) : Bijective A := by
  have h1 : Injective A := fun a b hab => by
    have h2 := fun v => DFunLike.congr_fun h v
    exact (h2 a).symm.trans ((congrArg G hab).trans (h2 b))
  exact ⟨h1, LinearMap.surjective_of_injective (f := A.toLinearMap) h1⟩

/-- A map which is an immersion with values in `V` at `e(y)` is one at `y`, after restriction to the part. -/
theorem bijective_mfderiv_restr (hR : C.IsRestr B e) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Q → V} {y : (NodedSurface.sigma Y').S} (h3 : Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) (fun x => g (B.u x)) (e y))) : Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) (fun x => g (C.u x)) y) := by
  have h4 : (fun x => g (C.u x)) = (fun x => g (B.u x)) ∘ e := funext fun x => by rw [comp_apply, hR.u]
  have h5 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) (fun x => g (B.u x)) (e y) := mdifferentiableAt_of_mfderiv_injective h3.1
  obtain ⟨k, g1, g2⟩ := hR.emb.inv y
  have he : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) e y := (hR.emb.smooth y).mdifferentiableAt (by simp)
  have h7 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) k (e y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e y) = ContinuousLinearMap.id ℝ E2 := by
    rw [← mfderiv_comp y (g2.mdifferentiableAt (by simp)) he, show k ∘ e = _root_.id from funext g1]
    exact mfderiv_id
  have h10 : Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e y) := bijective_of_comp_eq_id (A := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e y) (G := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) k (e y)) h7
  rw [h4, mfderiv_comp y h5 he]
  exact h3.comp h10

/-- A type at a point of the part. -/
theorem ConstraintAt.restr {A : Anchors B} {A' : Anchors C} (hR : C.IsRestr B e) {φ : Q → RN N} {ℛ : RN N → RN N} {T : ConstraintType (E := E) φ ℛ} {y : (NodedSurface.sigma Y').S} (h1 : ¬ C.IsTrivialCyl y) (h2 : ¬ B.IsTrivialCyl (e y)) (h : ConstraintAt A hB T (e y)) :
    ConstraintAt A' hC T y where
  center := h.center.trans (hR.u y).symm
  first h0 := ⟨h1, bijective_mfderiv_restr hR (g := fun q => T.H.h q) (h.first h0).2⟩
  second r hr := absurd (h.second r hr).1 h2

/-- **The restriction exists.** -/
theorem PreChart.exists_restr (D : PreChart δ B hB L R) {ρ : ℝ} (hρ : D.𝓕.IsNat ρ) (hR : C.IsRestr B e) {i : Fin (B.top + 1)} {l : ℕ} (hA : BuildingData.Agree e C B l) (hD : D.IsAdapted hC e i) (hL : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z') :
    ∃ D' : PreChart δ C hC (L.restr hL hR hC) (R.restr hL hR hC), D.IsRestr hR hL D' i := by
  classical
  have hPf : D.P.Finite := D.pts_eq ▸ D.K.pts.finite_toSet
  have hPc : ∀ z ∈ D.P, z ∈ D.K.pts := fun z hz => Finset.mem_coe.1 (D.pts_eq.symm.subset hz)
  obtain ⟨𝔭⟩ := exists_pieceEmbs hR hC hD.pair
  obtain ⟨𝓕₁, h1, h2⟩ := hρ.exists_restrict hC hPf (disjoint_left.2 fun z hz => (D.con z (hPc z hz)).1) D.stable hR 𝔭
  obtain ⟨κ, h4, h5⟩ := hR.exists_isCenter_resZ hC hB h2 (L.loopRestr hL hR hC) D.h₀
  obtain rfl : κ = 0 := funext fun z => h4 z ((hA.isIface_iff _ _).2 z.2)
  let A' : Anchors C :=
    { Υ := fun _ => (D.A.Υ i).preimage e hR.emb.injective.injOn
      nonempty := fun _ => hD.anchor.imp fun y hy => Finset.mem_preimage.2 hy
      floor := fun j x _ => by have h := hC.floor_le x; have h' := j.2; have h'' := hD.top; omega
      off := fun _ x hx h => D.A.off i _ (Finset.mem_preimage.1 hx) ((hR.punct x).2 h) }
  have hΥ : (⋃ j, (A'.Υ j : Set (NodedSurface.sigma Y').S)) ⊆ e ⁻¹' ⋃ i, D.A.Υ i := iUnion_subset fun j y hy => mem_iUnion.2 ⟨i, by simpa [A'] using hy⟩
  have hinv : ∀ (f : Building.Iso (bld hC) (bld hC)) (S : Set (NodedSurface.sigma Y').S), S.Finite → (∀ y ∈ S, f.φ.φ y ∈ S) → ∀ S' : Set (NodedSurface.sigma Y').S, S' = S → f.φ.φ '' S' = S' := by
    rintro f S hS h _ rfl
    exact Set.eq_of_subset_of_ncard_le (image_subset_iff.2 h) (ncard_image_of_injective _ f.φ.φ.injective).ge hS
  let 𝓕' : BuildingFamily C (e ⁻¹' D.P) (⋃ j, A'.Υ j) :=
    { S := 𝓕₁.S
      T := 𝓕₁.T
      𝔅 := 𝓕₁.𝔅
      complex := 𝓕₁.complex
      discs := 𝓕₁.discs
      free_agrees := 𝓕₁.free_agrees
      off := fun x hx y hy => 𝓕₁.off x hx y (hy.imp (fun h => hΥ h) _root_.id) }
  obtain ⟨lam, hlam⟩ := exists_defRestr (𝓕' := 𝓕') (fun c => hρ.natural c) (fun c => (h1 c).1) hR 𝔭
  let pts : Finset (NodedSurface.sigma Y').S := D.K.pts.preimage e hR.emb.injective.injOn
  have hpts : (pts : Set (NodedSurface.sigma Y').S) = e ⁻¹' D.P := by rw [Finset.coe_preimage, D.pts_eq]
  have hmem : ∀ y, y ∈ pts ↔ e y ∈ D.P := fun y => Set.ext_iff.1 hpts y
  have hA : ∀ (f : Building.Iso (bld hC) (bld hC)) j, f.φ.φ '' (A'.Υ j : Set (NodedSurface.sigma Y').S) = A'.Υ j := fun f j =>
    hinv f (e ⁻¹' (D.A.Υ i : Set (NodedSurface.sigma Y).S)) ((D.A.Υ i).finite_toSet.preimage hR.emb.injective.injOn) (fun y hy => hD.inv_anchor f y hy) _ (Finset.coe_preimage _ hR.emb.injective.injOn)
  have hcore : ∀ z ∈ pts, ∀ x ∈ C.punct ∪ (NodedSurface.sigma Y').nodalPts, z ∉ (𝓕'.𝔅.chart x).symm '' closedBall 0 1 := by
    rintro z hz x hx ⟨w, hw, rfl⟩
    have hz' := hPc _ ((hmem _).1 hz)
    exact disjoint_left.1 (D.K.core _ hz' (e x) (hR.mem_ends hC hx)) (D.K.self_mem hz') ⟨w, hw, (h2 x hx w hw).symm⟩
  obtain ⟨K, k1, k2, -, k4, k5, k6⟩ := exists_constraints hC 𝓕'.𝔅 (L.restr hL hR hC) A' (ℛ := R.toFun) hA pts (fun f z hz => (hmem _).2 (hD.inv_pts f z ((hmem z).1 hz)))
    hcore (fun z hz j h => (D.con _ (hPc _ ((hmem z).1 hz))).2.1 i ((Finset.mem_preimage (hf := hR.emb.injective.injOn)).1 h)) (fun y => D.K.type (e y))
    (fun f z hz => hD.inv_type f z ((hmem z).1 hz)) (fun z hz => (D.con _ (hPc _ ((hmem z).1 hz))).2.2.1.restr hR (hD.not_cyl z).1 (hD.not_cyl z).2) (U := fun _ => univ) (fun _ _ => univ_mem) h5
  · refine ⟨{
      A := A', P := e ⁻¹' D.P, 𝓕 := 𝓕', K := K, v₀ := _, h₀ := h5, split := fun c => (h1 c).2, pts_eq := by rw [k1, hpts], hP := fun f => ?_, hL := fun z z' h h' => ?_, anchor_spec := fun j x hx => ⟨(hD.not_cyl x).1, fun h => ?_⟩,
      stable := 𝔭.hasStable hR D.stable, con := fun z hz => ?_, hK := k4, center_dom := k5, center_kap := k6 }, h2, fun c => (h1 c).1, rfl, fun j y => Finset.mem_preimage (hf := hR.emb.injective.injOn), fun y => congrFun k2 y, rfl, _, 𝔭, lam, hlam⟩
    · exact hinv f _ (hPf.preimage hR.emb.injective.injOn) (fun y hy => hD.inv_pts f y hy) _ rfl
    · exact hL _ _ ((hR.orbit z).symm.trans (h.trans (hR.orbit z'))) (by rw [← hR.orbit]; exact h')
    · exact (D.anchor_spec i _ ((Finset.mem_preimage (hf := hR.emb.injective.injOn)).1 hx)).2 ((hR.special x).2 h)
    · rw [k1] at hz
      obtain ⟨c1, c2, c3, c4⟩ := D.con _ (hPc _ ((hmem z).1 hz))
      refine ⟨fun h => c1 ((hR.special z).2 h), fun j h => c2 i ((Finset.mem_preimage (hf := hR.emb.injective.injOn)).1 h), ?_, fun h => ?_⟩
      · rw [k2]
        exact c3.restr hR (hD.not_cyl z).1 (hD.not_cyl z).2
      · rw [k2] at h
        obtain ⟨c5, c6⟩ := c4 h
        rw [hR.u]
        refine ⟨?_, ?_⟩
        · rintro ⟨w, O, hO, γ, hγ, h'⟩
          exact c5 ⟨e w, O, (hR.orbit w).symm.trans hO, γ, hγ, h'⟩
        · rintro ⟨w, hw, h'⟩
          exact c6 ⟨e w, (hR.special w).2 hw, (hR.u w).symm.trans h'⟩

end Restrict

end SFT
