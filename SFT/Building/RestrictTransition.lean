import SFT.Building.RestrictFamily
import SFT.Building.SmoothFamilyTransition
import SFT.Building.FamilyConverge
import SFT.Building.DropCylinderDrop

/-!
# Restricted families and their transitions into charts

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4, Theorem 3.12, Lecture 12.1; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.3.

* `IsPart.isRestr`, `IsDrop.isRestr`, `IsRestr.pull`: a part of a building lies in the building; so does the building of the floors which are not dropped, whose interface pairs are chains of pairs joined by trivial cylinders. The same for the building on an isomorphic surface.
* `IsPart.fst_eq`, `IsDrop.fst_eq`: the two points of an interface pair lie in the same surface `Y_c`.
* **`BuildingFamily.IsNat.exists_restriction`**: the restriction of a natural family along `e` with its discs, loops, maps, structures and its centre.
* `ChartData.exists_restriction`: this for a chart with a natural family; `exists_sigma_part`: every part of a building, on a surface `⨆ Y'`, satisfies the hypotheses.
* **`BuildingFamily.exists_transition_center`**: for every family `𝓕` of a building `B` with a centre and every chart `X'` at a building isomorphic to `B` there is an sc-smooth transition map near the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-! ## 1. Parts and buildings with fewer floors -/

namespace BuildingData

section Restr

variable {X Y Z : NodedSurface} {B : BuildingData H X} {W : Set X.S} {l h m k : ℕ} {δ₁ : OrbitsStar H → ℝ}

/-- A part of a building lies in the building. -/
theorem IsPart.isRestr (hp : B.IsPart W l h) (hB : B.IsBuilding k δ₁) : (B.restrict hp.clopen l h).IsRestr B (X.incl hp.clopen) := hp.agree.isRestr hB.floor_node

/-- **The building of the floors which are not dropped lies in the building.** -/
theorem IsDrop.isRestr {C : BuildingData H Y} {e : Y.S → X.S} (hD : IsDrop B W m C e) (hW : B.IsRange W l m) (hB : B.IsBuilding k δ₁) (hC : C.IsBuilding k δ₁) : C.IsRestr B e where
  emb := hD.emb
  posAll := hD.posAll
  negAll := hD.negAll
  mark := hD.mark
  special := hD.special_iff hW hB hC
  node y y' h1 := (hD.node y y').1 h1
  orbit := hD.orbit
  a := hD.a
  u := hD.u
  angle y y' _ h2 := by
    have hy := hD.range.subset ⟨y, rfl⟩
    have hy' := hD.range.subset ⟨y', rfl⟩
    exact hD.angle y y' _ (.base hy.1 hy.2.2 h2 hy'.1)

/-- The same for the building on an isomorphic surface. -/
theorem IsRestr.pull {C : BuildingData H Y} {e : Y.S → X.S} (hR : C.IsRestr B e) (φ : Z.Iso Y) : (C.pull φ).IsRestr B fun z => e (φ.φ z) where
  emb := hR.emb.comp (NodedSurface.isEmb_iso φ)
  posAll z := (hR.posAll _).trans (by rw [posAll_pull]; rfl)
  negAll z := (hR.negAll _).trans (by rw [negAll_pull]; rfl)
  mark z := hR.mark _
  special z := (hR.special _).trans (by rw [special_pull]; rfl)
  node z z' h1 := hR.node _ _ ⟨(φ.mem_nodes_iff z z').2 h1.1, h1.2⟩
  orbit z := hR.orbit _
  a z := hR.a _
  u z := hR.u _
  angle z z' h1 h2 := by
    have h3 := hR.angle _ _ ((isIface_pull C φ z z').1 h1) h2
    change Prod.map (φ.D z) (φ.D z') ⁻¹' C.angle (φ.φ z) (φ.φ z') = _
    rw [h3]
    ext v
    have a1 := hR.emb.tm_comp (NodedSurface.isEmb_iso φ) z v.1
    have a2 := hR.emb.tm_comp (NodedSurface.isEmb_iso φ) z' v.2
    exact (congrArg (· ∈ B.angle (e (φ.φ z)) (e (φ.φ z'))) (Prod.ext a1 a2)).symm.to_iff

end Restr

section Sigma

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {W : Set (NodedSurface.sigma Y).S}

theorem IsIface.fst_eq {z q : (NodedSurface.sigma Y).S} (h : B.IsIface z q) : z.1 = q.1 := by
  obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 h.1
  rfl

theorem fst_eq_of_mem_component {z q : (NodedSurface.sigma Y).S} (h : z ∈ connectedComponent q) : z.1 = q.1 := by
  let _ : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  have h1 : Continuous fun z : (NodedSurface.sigma Y).S => z.1 := continuous_sigma fun _ => continuous_const
  exact (isPreconnected_connectedComponent.image _ h1.continuousOn).subsingleton ⟨_, h, rfl⟩ ⟨_, mem_connectedComponent, rfl⟩

/-- The two ends of a chain lie in the same surface `Y_c`. -/
theorem Chain.fst_eq {z q : (NodedSurface.sigma Y).S} {R : Set (E2 × E2)} (h : Chain B W z q R) : z.1 = q.1 := by
  induction h with
  | base _ _ h _ => exact h.fst_eq
  | step _ _ hp h _ ih => exact ih.trans ((fst_eq_of_mem_component hp.2.2.1).symm.trans h.fst_eq)

theorem IsDrop.fst_eq {Z : NodedSurface} {C : BuildingData H Z} {e : Z.S → (NodedSurface.sigma Y).S} {m : ℕ} (hD : IsDrop B W m C e) (y y' : Z.S) (h : C.IsIface y y') : (e y).1 = (e y').1 := by
  obtain ⟨R, hR⟩ := (hD.iface y y').1 h
  exact hR.fst_eq

theorem IsPart.fst_eq {l h : ℕ} (hp : B.IsPart W l h) (y y' : ((NodedSurface.sigma Y).clopen hp.clopen).S) (h1 : (B.restrict hp.clopen l h).IsIface y y') :
    ((NodedSurface.sigma Y).incl hp.clopen y).1 = ((NodedSurface.sigma Y).incl hp.clopen y').1 := by
  obtain ⟨c, x, h2, h3⟩ := mem_nodes_sigma.1 ((hp.agree.nodes _ _).2 h1.1)
  rw [h2, h3]

end Sigma

end BuildingData

/-! ## 2. The restriction -/

section Restriction

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} {N : ℕ} {δ : WeightSequence J}

/-- **The restriction of a natural family along `e`.** Let `C` lie in `B` by `e`, such that `e` maps the two points of every interface pair of `C` into one surface `Y_c`. For a natural family `𝓕` of `B` with stable components, loops `L` which depend on the orbits only, and a centre `v₀`,
there are a family `𝓕'` of `C` with the points `e⁻¹(P)`, integers `κ` and a complex linear map `λ`, such that

* the deformations of `𝓕'` are natural and split, and the discs of `𝓕'` are those of `𝓕`: `e ∘ (𝔅'_y)⁻¹ = (𝔅_{e(y)})⁻¹` on the unit disc;
* the map of `res_κ(v)` for the loops `L ∘ e` is the map of `v`, composed with `e`, off the punctures;
* `κ` is `0` at the pairs which are interface pairs of `B`, and `res_κ(v₀)` is a centre of `C`;
* for `v` near `0` all structures `j(v)`, `j'(λ v)` are defined, and `e` is holomorphic from `j'(λ v)` to `j(v)`. -/
theorem BuildingFamily.IsNat.exists_restriction [T2Space Q] {P F : Set (NodedSurface.sigma Y).S} {𝓕 : BuildingFamily B P F} {ρ : ℝ} (h𝓕 : 𝓕.IsNat ρ) (hB : B.IsBuilding 3 (δ.δ 0).δ) (hC : C.IsBuilding 3 (δ.δ 0).δ)
    (hP : P.Finite) (hPs : Disjoint P B.special) (hst : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)) (hR : C.IsRestr B e) (hq : ∀ y y', C.IsIface y y' → (e y).1 = (e y').1)
    (L : BaseLoops B N) (hL : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z') {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) :
    ∃ (𝔭 : PieceEmbs e) (𝓕' : BuildingFamily C (e ⁻¹' P) (e ⁻¹' F)) (κ : IfacePair C → ℤ) (lam : 𝓕.DefPar →L[ℂ] 𝓕'.DefPar),
      (∀ c', IsNatural (𝓕'.S.G c').𝔡 ∧ IsSplit (𝓕'.S.G c').𝔡) ∧ DiscRestr 𝓕'.𝔅 𝓕.𝔅 e ∧
      (∀ (v : (ZSp δ hB N) 0), ∀ y ∉ C.punct, mapOf δ 𝓕'.𝔅 (L.restr hL hR hC) hC (hR.resZ hC hB κ v) y = mapOf δ 𝓕.𝔅 L hB v (e y)) ∧
      (∀ z, B.IsIface (e z.1.1) (e z.1.2) → κ z = 0) ∧ IsCenter 𝓕'.𝔅 (L.restr hL hR hC) (hR.resZ hC hB κ v₀) ∧
      (∀ᶠ v in 𝓝 (0 : 𝓕.DefPar), (∀ c, v c ∈ (𝓕.S.G c).𝔡.V) ∧ ∀ c', lam v c' ∈ (𝓕'.S.G c').𝔡.V) ∧
      ∀ v : 𝓕.DefPar, (∀ c, v c ∈ (𝓕.S.G c).𝔡.V) → (∀ c', lam v c' ∈ (𝓕'.S.G c').𝔡.V) → ∀ c' y w,
        tf (𝔭.f c').f y (((𝓕'.S.G c').𝔡.j (lam v c')).J y w) = ((𝓕.S.G (𝔭.κ c')).𝔡.j (v (𝔭.κ c'))).J ((𝔭.f c').f y) (tf (𝔭.f c').f y w) := by
  obtain ⟨𝔭⟩ := exists_pieceEmbs hR hC hq
  obtain ⟨𝓕', h1, h2⟩ := h𝓕.exists_restrict hC hP hPs hst hR 𝔭
  have h3 := L.loopRestr hL hR hC
  obtain ⟨κ, h4, h5⟩ := hR.exists_isCenter_resZ hC hB h2 h3 h₀
  obtain ⟨lam, -, h6, h7⟩ := 𝔭.exists_defPar (fun c => h𝓕.natural c) (fun c' => (h1 c').1) hR
  exact ⟨𝔭, 𝓕', κ, lam, h1, h2, fun v y hy => hR.mapOf_resZ hC hB h2 h3 κ v hy, h4, h5, h6, h7⟩

/-- **The restriction of the family of a chart**, if this family is natural: the other hypotheses are properties of every chart. -/
theorem ChartData.exists_restriction [T2Space Q] (X : ChartData δ) {ρ : ℝ} (h𝓕 : X.𝓕.IsNat ρ) {C : BuildingData H (NodedSurface.sigma Y')} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma X.Y).S} (hC : C.IsBuilding 3 (δ.δ 0).δ) (hR : C.IsRestr X.B e)
    (hq : ∀ y y', C.IsIface y y' → (e y).1 = (e y').1) :
    ∃ (𝔭 : PieceEmbs e) (𝓕' : BuildingFamily C (e ⁻¹' X.P) (e ⁻¹' ⋃ i, X.A.Υ i)) (κ : IfacePair C → ℤ) (lam : X.𝓕.DefPar →L[ℂ] 𝓕'.DefPar),
      (∀ c', IsNatural (𝓕'.S.G c').𝔡 ∧ IsSplit (𝓕'.S.G c').𝔡) ∧ DiscRestr 𝓕'.𝔅 X.𝓕.𝔅 e ∧
      (∀ (v : (ZSp δ X.hB X.N) 0), ∀ y ∉ C.punct, mapOf δ 𝓕'.𝔅 (X.L.restr X.hL hR hC) hC (hR.resZ hC X.hB κ v) y = mapOf δ X.𝓕.𝔅 X.L X.hB v (e y)) ∧
      (∀ z, X.B.IsIface (e z.1.1) (e z.1.2) → κ z = 0) ∧ IsCenter 𝓕'.𝔅 (X.L.restr X.hL hR hC) (hR.resZ hC X.hB κ X.v₀) ∧
      (∀ᶠ v in 𝓝 (0 : X.𝓕.DefPar), (∀ c, v c ∈ (X.𝓕.S.G c).𝔡.V) ∧ ∀ c', lam v c' ∈ (𝓕'.S.G c').𝔡.V) ∧
      ∀ v : X.𝓕.DefPar, (∀ c, v c ∈ (X.𝓕.S.G c).𝔡.V) → (∀ c', lam v c' ∈ (𝓕'.S.G c').𝔡.V) → ∀ c' y w,
        tf (𝔭.f c').f y (((𝓕'.S.G c').𝔡.j (lam v c')).J y w) = ((X.𝓕.S.G (𝔭.κ c')).𝔡.j (v (𝔭.κ c'))).J ((𝔭.f c').f y) (tf (𝔭.f c').f y w) :=
  h𝓕.exists_restriction X.hB hC (X.pts_eq ▸ X.K.pts.finite_toSet) (disjoint_left.2 fun z hz => (X.con z (Finset.mem_coe.1 (X.pts_eq.symm.subset hz))).1) X.stable hR hq X.L X.hL X.h₀

/-- **Every part of a building satisfies the hypotheses**, on a surface `⨆ Y'` which is isomorphic to the part. -/
theorem exists_sigma_part [T2Space Q] {W : Set (NodedSurface.sigma Y).S} {l h : ℕ} (hB : B.IsBuilding 3 (δ.δ 0).δ) (hp : B.IsPart W l h) :
    ∃ (I₁ : Type) (_ : Fintype I₁) (Y₁ : I₁ → NodalSurface 0) (φ : (NodedSurface.sigma Y₁).Iso ((NodedSurface.sigma Y).clopen hp.clopen)),
      ((B.restrict hp.clopen l h).pull φ).IsBuilding 3 (δ.δ 0).δ ∧ ((B.restrict hp.clopen l h).pull φ).IsRestr B (fun z => (NodedSurface.sigma Y).incl hp.clopen (φ.φ z)) ∧
      ∀ y y', ((B.restrict hp.clopen l h).pull φ).IsIface y y' → ((NodedSurface.sigma Y).incl hp.clopen (φ.φ y)).1 = ((NodedSurface.sigma Y).incl hp.clopen (φ.φ y')).1 := by
  obtain ⟨I₁, hI, Y₁, ⟨φ⟩⟩ := ((NodedSurface.sigma Y).clopen hp.clopen).exists_iso_sigma
  exact ⟨I₁, Fintype.ofFinite I₁, Y₁, φ, (hp.isBuilding hB le_rfl (δ.δ 0).pos).pull φ le_rfl (δ.δ 0).pos, (hp.isRestr hB).pull φ, fun y y' h1 => hp.fst_eq _ _ ((BuildingData.isIface_pull _ φ y y').1 h1)⟩

end Restriction

/-! ## 3. The transition near the centre -/

section Transition

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} [T2Space Q] {δ : WeightSequence J}

/-- **The transition from a family into a chart, near the centre.** Let `𝓕` be a family of the building `B` with loops `L` and a centre `v₀`, and `X'` a chart at a building isomorphic to `B`. There are an open neighbourhood `O` of `(0, 0, v₀, 0)` and a map `f`, which maps this point to the centre
of `X'` and is sc-smooth on `O ∩ {r ≥ 0}`, such that for all `q ∈ O` with `r ≥ 0` for which the glued data `Ψ(q)` are a building with values in `ℝ × Q`, `f(q) ∈ O'` and `Ψ(q)` is isomorphic to `Ψ'(f(q))`. For `𝓕` one can take the restriction of a natural family. -/
theorem BuildingFamily.exists_transition_center [CompactSpace Q] {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F) (L : BaseLoops B N) {β : ℝ → ℝ} (hβ : IsCutoff β)
    {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) (X' : ChartData δ) (Φ : Building.Iso (bld hB) (bld X'.hB)) :
    ∃ (O : Set ((𝓕.PSp N hB) 0)) (f : (𝓕.PSp N hB) 0 → X'.Sp 0), IsOpen O ∧ 𝓕.pZero N hB v₀ ∈ O ∧ f (𝓕.pZero N hB v₀) = X'.center ∧
      IsScSmooth (E := 𝓕.PSp N hB) (F := X'.Sp) (O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) f ∧
      ∀ p ∈ O, (∀ m, 0 ≤ p.1.1 m) → ∀ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ,
        (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 ζ).2 ∈ range L.emb) →
        ∃ hp' : f p ∈ X'.O, Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (X'.glued (f p) hp')) := by
  obtain ⟨h1, hb, h2, ⟨Φ₁⟩⟩ := FamConv.exists_center_member (𝓕 := 𝓕) (L := L) (β := β) hβ h₀
  obtain ⟨Φ₂, -⟩ := X'.exists_isoCenter
  exact X'.hasSmoothFamilyTransition 𝓕 L hβ (mem_glueDom_of_zero rfl rfl) h1 hb h2 X'.center_mem (Φ₁.symm.trans (Φ.trans Φ₂))

end Transition

end SFT
