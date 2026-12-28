import SFT.Orientation.FaceSetupChart
import SFT.Orientation.GermRelatedAt
import SFT.Orientation.GermDataFamily
import SFT.Orientation.CentreOr
import SFT.Orientation.TransportExists
import SFT.Invariance.FacePathEquation

/-!
# One system of charts at a floor germ, with its own germ

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14.1 and 18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The choices for the sign rule at a face are made over one system `F` of compatible charts at the building `x`, whose parts are the two floors.

* `GermSetup`: the system `F`, a domain and a path for its variations, the maps `Λ_z` on the forms over the trivial cylinders, the two parts, and the data `GermChart` for the chart `F.T`. **`IsFloorGerm.nonempty_germSetup`**: they exist at every floor germ whose floors have no nodes.
* `GermSetup.own`: the germ of `F` at `x` itself, seen from `u₀ = 0`. Its linear form is `ρ' = -r`, `FaceSetup.outAt`. `own_isFloorGerm`, `out_spec`, `own_dgb_eq_zero`: the conditions on this germ.
* `GermSetup.nonempty_change`: the change from any other floor germ at `x` to the own germ.
* `GermChange.onto_back`, `FaceSetup.onto_own`, **`GermSetup.own_onto`**: if the variations of the parts are independent for one floor germ, then also for the own germ.
* `GermSetup.exists_related`: related operators along `𝔤` give related operators along the own germ. `GermSetup.exists_germData`: the data `GermFamily` and `GermData` exist, for the same constants of the necks, over the chart of the same system.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT
open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler RetractBundle SFT.Perturbation StrongPolyfoldBundle SFT.Orientation

/-! ## 1. Independent variations pass to another germ -/

namespace GermChange

universe w

variable {A : SEP.{w}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B B' : Type} [Fintype B] [Fintype B'] {xb : B → A.X.PObj.Level 1} {xb' : B' → A.X.PObj.Level 1} {Y Y' : Type} {G : Y → ScBanach} {G' : Y' → ScBanach}
  {𝔤 : PartGerm A f x xb G} {𝔤' : PartGerm A f x xb' G'} {hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet} {hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet} {hxb' : ∀ b, A.X.PObj.levelVal 1 (xb' b) ∈ A.X.PObj.smoothSet}
  {ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ} {ρ' : ↥(𝔤'.point hx).T →L[ℝ] ℝ} {bu bv : B} {bu' bv' : B'} (Δ : GermChange 𝔤 𝔤' hx hxb hxb' ρ ρ' bu bv bu' bv')
include Δ

/-- **Independent variations.** Let `S₁`, `S₁'` be corresponding operators which have the unperturbed values over the cylinders for `𝔤` and `𝔤'`, and let there be forms with given restrictions to the parts of `𝔤'` and the value `0` over the cylinders, such that forms with the value `0` for `𝔤'` have the value `0` for `𝔤`. If the variations of the parts are independent for `𝔤`, then also for `𝔤'`. -/
theorem onto_back (hne : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv) (hall' : ∀ b, b = bu' ∨ b = bv') {S₁' : ↥(𝔤'.point hx).T →L[ℝ] ↥(𝔤'.point hx).K} {S₁ : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (e₁ : ∀ t, S₁ ((𝔤'.point hx).transferT (𝔤.point hx) t) = (𝔤'.point hx).transferK (𝔤.point hx) (S₁' t))
    (h₁ : ∀ v y, 𝔤.val hx y (S₁ (𝔤.dg hx v)) = 𝔤.dY f y v) (h₁' : ∀ v y, 𝔤'.val hx y (S₁' (𝔤'.dg hx v)) = 𝔤'.dY f y v) (hext : ∀ κ : ∀ b, ↥(𝔤'.pointb hxb' b).K, ∃ k, (∀ b, 𝔤'.res hx hxb' b k = κ b) ∧ ∀ y, 𝔤'.val hx y k = 0)
    (hcol : ∀ k, (∀ y, 𝔤'.val hx y k = 0) → ∀ y, 𝔤.val hx y ((𝔤'.point hx).transferK (𝔤.point hx) k) = 0) (honto : 𝔤.Onto) : 𝔤'.Onto := fun τ w => by
  let K₀ := (𝔤'.point hx).transferK (𝔤.point hx)
  let τ' : ∀ b, ↥(𝔤'.pointb hxb' b).T := fun b => ⟨chartVec (𝔤'.cb b).isChart (τ b).1, chartVec_mem_T (𝔤'.pointb hxb' b) (congrArg (A.X.PObj.levelVal 1) (τ b).2)⟩
  let k' : ↥(𝔤'.point hx).K := ⟨𝔤'.c.fiberLin 𝔤'.mem w, fiberLin_mem_K (𝔤'.point hx) w⟩
  obtain ⟨σ, s1, s2, -⟩ := exists_family_of_two hne hall (α := fun b => ↥(𝔤.pointb hxb b).T) (fun _ _ => True) (a := Δ.Tu (τ' bu')) (a' := Δ.Tv (τ' bv')) trivial trivial
  obtain ⟨v, hv, hvY⟩ := honto.exists_variation (hx := hx) (hxb := hxb) σ (K₀ k')
  have h1 : ∀ b, 𝔤'.dgb hxb' b (Δ.j v) = τ' b := fun b => by
    rcases hall' b with rfl | rfl
    · exact Δ.Tu.injective ((Δ.dgb_u v).symm.trans ((congrFun hv bu).trans s1))
    · exact Δ.Tv.injective ((Δ.dgb_v v).symm.trans ((congrFun hv bv).trans s2))
  refine ⟨Δ.j v, fun b => congrArg Subtype.val (h1 b), fun y => ?_⟩
  let k := S₁' (𝔤'.dg hx (Δ.j v)) - k'
  have h2 : K₀ k = S₁ (𝔤.dg hx v) - K₀ k' := (map_sub K₀ _ _).trans (congrArg (· - K₀ k') ((e₁ _).symm.trans (congrArg S₁ (Δ.dg_eq v).symm)))
  obtain ⟨k₀, h3, h4⟩ := hext fun b => 𝔤'.res hx hxb' b k
  have h5 : K₀ (k₀ - k) = 0 := by
    refine 𝔤.res_val_injective hx hxb _ (funext fun b => ?_) (funext fun z => ?_)
    · change 𝔤.res hx hxb b (K₀ (k₀ - k)) = 0
      rcases hall b with rfl | rfl
      · refine (Δ.res_u _).trans ((congrArg _ ((map_sub (𝔤'.res hx hxb' bu') _ _).trans (sub_eq_zero.2 (h3 bu')))).trans (map_zero _))
      · refine (Δ.res_v _).trans ((congrArg _ ((map_sub (𝔤'.res hx hxb' bv') _ _).trans (sub_eq_zero.2 (h3 bv')))).trans (map_zero _))
    · change 𝔤.val hx z (K₀ (k₀ - k)) = 0
      have h6 : 𝔤.val hx z (K₀ k) = 0 := (congrArg (𝔤.val hx z) h2).trans ((map_sub (𝔤.val hx z) _ _).trans (sub_eq_zero.2 ((h₁ v z).trans (congrFun hvY z))))
      exact (congrArg (𝔤.val hx z) (map_sub K₀ _ _)).trans ((map_sub (𝔤.val hx z) _ _).trans ((congrArg₂ (· - ·) (hcol k₀ h4 z) h6).trans (sub_zero _)))
  have h7 : k₀ = k := sub_eq_zero.1 (K₀.injective (h5.trans (map_zero K₀).symm))
  have h8 : 𝔤'.val hx y k = 0 := h7 ▸ h4 y
  exact (h₁' (Δ.j v) y).symm.trans (sub_eq_zero.1 ((map_sub (𝔤'.val hx y) _ _).symm.trans h8))

end GermChange

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 2. Independent variations for the germ of compatible charts -/

namespace FaceSetup

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {x : R.S.A.X.PObj.Level 1}
  {𝒥 𝒥' : Type} [Fintype 𝒥] [Fintype 𝒥'] {F : FaceSetup R x 𝒥'} {U : Set (F.X.Var 0)} (G : F.GermDom U) {ι : Type} [Fintype ι] (Λ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))
  {u₀ : F.X.Var 0} {hu₀ : u₀ ∈ U} {h₀ : u₀ ∈ F.X.Var.smooth} {xb : 𝒥 → R.S.A.X.PObj.Level 1} {xb' : 𝒥' → R.S.A.X.PObj.Level 1} {hx : R.S.A.X.PObj.levelVal 1 x = (F.germ G Λ).pt u₀} {hxb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) = (F.germ G Λ).ptb b u₀}
  {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Y : Type} {G₁ : Y → ScBanach} {𝔤 : PartGerm R.S.A R.F x xb G₁}
  {𝔤' : PartGerm R.S.A R.F x xb' fun _ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} (e : 𝔤'.toVarGerm = F.germShift G Λ hu₀ h₀ hx hxb) {bv bu : 𝒥} {bv' bu' : 𝒥'}
  {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet} {hyb' : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) ∈ R.S.A.X.PObj.smoothSet}
  {ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ} {ρ' : ↥(𝔤'.point hys).T →L[ℝ] ℝ} (Δ : GermChange 𝔤 𝔤' hys hyb hyb' ρ ρ' bu bv bu' bv')
  [ParacompactSpace ((Fin 1 → ℝ) × R.S.A.Obj)] [ParacompactSpace (pullbackSpace R.S.A.P (Prod.snd : (Fin 1 → ℝ) × R.S.A.Obj → R.S.A.Obj))]

include e Δ in
set_option maxHeartbeats 1000000 in
/-- **The variations of the parts are independent for the germ of compatible charts at `u₀ = 0`**, if they are independent for some floor germ `𝔤` at `x`. -/
theorem onto_own (γ : F.X.OpenPath U) (hΛ : F.CylInj Λ) (hV : F.VanishCond Λ) (hc : F.CylHol) (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hbump : R.S.A.X.PObj.AdmitsBumpFunctions) (hf : R.S.A.B.IsScFredholmSection R.F)
    (h0 : u₀ = 0) (hg : IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv bu) (hall' : ∀ b, b = bu' ∨ b = bv') (honto : 𝔤.Onto) : 𝔤'.Onto := by
  have h1 := exists_zero_section G Λ γ hV hc ha hbump hf.isScSmooth h0 e
  refine Δ.onto_back hg.ne hg.all hall' (fun t => (𝔤'.point hys).stabT_transferT (𝔤.point hys) hf h1.choose_spec.1 h1.choose_spec.2.2.1 t) (𝔤.val_stabT hys hf h1.choose_spec.1 h1.choose_spec.2.2.1 (eventually_value G Λ hg hys h1.choose_spec.2.1 h1.choose_spec.2.2.2.1))
    (𝔤'.val_stabT hys hf h1.choose_spec.1 h1.choose_spec.2.2.1 h1.choose_spec.2.2.2.2) (fun κ => ?_) (fun k hk y => val_col G Λ e hys γ hΛ h0 hg k hk y) honto
  have h2 := exists_ext_shift G Λ hV e hys hyb' κ
  exact ⟨h2.choose, fun b => Subtype.ext (h2.choose_spec.1 b), h2.choose_spec.2⟩

omit [Fintype 𝒥] [ParacompactSpace ((Fin 1 → ℝ) × R.S.A.Obj)] [ParacompactSpace (pullbackSpace R.S.A.P (Prod.snd : (Fin 1 → ℝ) × R.S.A.Obj → R.S.A.Obj))] in
/-- The conditions on the linear form `-r`, for the germ of compatible charts as a germ with parts. -/
theorem outAt_own (hO : F.X.center + F.X.ins 0 u₀ ∈ F.X.O) (h1 : F.B.top = 1) : (∀ t, F.outAt G Λ e hys t = 0 ↔ ∃ w, 𝔤'.dg hys w = t) ∧
    ∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤'.point hys).T), t.1 = chartVec 𝔤'.c.isChart α.1 → 0 < F.outAt G Λ e hys t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1 :=
  ⟨F.outAt_eq_zero_iff G Λ e hys hO h1, F.outAt_not_inward G Λ e hys hO⟩

end FaceSetup

/-! ## 3. The system of charts -/

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ}

/-- **One system of compatible charts at `x` for all choices of the sign rule at a face.** `F` is the system; its parts are the two floors, `bv` the lower and `bu` the upper one, and the floors have no nodes. `G` is a domain for the variations, `γ` a path in it which opens the nodes of the floors, and the maps `Λ_z` determine the forms over the trivial cylinders. `𝔠` are the choices for the chart `F.T`, for the decorations `d`, `d'` of the floors. -/
structure GermSetup (x : R.S.A.X.PObj.Level 1) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u) where
  𝒥 : Type
  fin : Fintype 𝒥
  F : FaceSetup R x 𝒥
  U : Set (F.X.Var 0)
  G : F.GermDom U
  γ : F.X.OpenPath U
  N : ℕ
  Λ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (Fin N → ℝ)
  bv : 𝒥
  bu : 𝒥
  𝔠 : GermChart F.T 𝔉 hv hu M d d'
  parts : letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    F.HasParts
  cylInj : F.CylInj Λ
  vanish : F.VanishCond Λ
  cylHol : F.CylHol
  low : (F.𝔓.i bv).1 = 0
  upp : (F.𝔓.i bu).1 = 1
  ne : bu ≠ bv
  all : ∀ b, b = bu ∨ b = bv
  noNode : ∀ b, IsEmpty (FloorNode (F.𝔓.C b))

variable {x : R.S.A.X.PObj.Level 1} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u}

/-- **The system exists at every floor germ** whose floors have no nodes, for decorations of the floors which fit to the matching. -/
theorem IsFloorGerm.nonempty_germSetup {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝒥' : Type} {xb : 𝒥' → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Y : Type} {G : Y → ScBanach} {𝔤 : VarGerm R.S.A x xb G} {bv' bu' : 𝒥'} (hg : IsFloorGerm hv hu M T Tb 𝔤 bv' bu')
    (nv : v.IsSmoothFloor) (nu : u.IsSmoothFloor) (hb : 𝔉.IsBased bp) (hd : Fits M d d') (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : IsSection R.S.A.P R.F) (hsm : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) :
    Nonempty (GermSetup x 𝔉 hv hu M d d') := by
  obtain ⟨𝒥, h𝒥, F, -, U, G, γ, N, Λ, bv, bu, ⟨𝔠⟩, -, h1, h2, h3, h4, -, h5, h6, h7, h8, h9⟩ := hg.exists_setup_path_germChart ha hs nv nu hb hd hsm
  obtain ⟨⟨fv⟩, ⟨fu⟩⟩ := FaceSetup.nonempty_iso_parts G hv hu hg.nv hg.nu M h5 h6 h8 h9
  have key : ∀ b {w : Building H 3 (δ.δ 0).δ}, w.IsSmoothFloor → Building.Iso w ((F.Tb b).bld (R.S.A.X.PObj.levelVal 1 (F.xb b))) → IsEmpty (FloorNode (F.𝔓.C b)) := fun b w hw f => by
    obtain ⟨g⟩ := (F.Tb b).nonempty_iso_centre (congrArg Subtype.val (F.ptb_center b))
    exact ChartData.isEmpty_floorNode (X := F.Xb b) (Building.Iso.isSmoothFloor (f.trans g) hw)
  refine ⟨⟨𝒥, h𝒥, F, U, G, γ, N, Λ, bv, bu, 𝔠, h1, h2, h3, h4, h5, h6, h7, h8, fun b => ?_⟩⟩
  rcases h8 b with rfl | rfl
  · exact key _ nu fu
  · exact key _ nv fv

namespace GermSetup

attribute [instance] GermSetup.fin GermSetup.noNode

variable (𝔰 : GermSetup x 𝔉 hv hu M d d')

theorem top : 𝔰.F.B.top = 1 := 𝔰.𝔠.top

/-- The two parts lie on different levels. -/
theorem injective_i : Injective 𝔰.F.𝔓.i := fun b b' h => by
  have h1 := 𝔰.low
  have h2 := 𝔰.upp
  have h3 := congrArg Fin.val h
  rcases 𝔰.all b with rfl | rfl <;> rcases 𝔰.all b' with rfl | rfl
  · rfl
  · omega
  · omega
  · rfl

/-! ## 4. The own germ -/

/-- The point `u₀ = 0` of the variations: the start of the path. -/
def u₀ : 𝔰.F.X.Var 0 := 𝔰.γ.u ((0 : Fin 1 → ℝ) 0)

theorem u₀_eq : 𝔰.u₀ = 0 := 𝔰.γ.u_zero (le_refl (0 : ℝ))

theorem u₀_mem : 𝔰.u₀ ∈ 𝔰.U := 𝔰.γ.u_mem _

theorem u₀_smooth : 𝔰.u₀ ∈ 𝔰.F.X.Var.smooth := 𝔰.γ.u_smooth 𝔰.F.smooth_v₀ _

theorem pt_u₀ : R.S.A.X.PObj.levelVal 1 x = (𝔰.F.germ 𝔰.G 𝔰.Λ).pt 𝔰.u₀ := (FaceSetup.pathPt_zero 𝔰.G 𝔰.γ 𝔰.Λ (le_refl (0 : ℝ))).symm

theorem ptb_u₀ (b : 𝔰.𝒥) : R.S.A.X.PObj.levelVal 1 (𝔰.F.xb b) = (𝔰.F.germ 𝔰.G 𝔰.Λ).ptb b 𝔰.u₀ := (FaceSetup.pathPtb_zero 𝔰.G 𝔰.γ 𝔰.Λ b (le_refl (0 : ℝ))).symm

/-- The objects of the parts are smooth. -/
theorem xb_mem_smoothSet (b : 𝔰.𝒥) : R.S.A.X.PObj.levelVal 1 (𝔰.F.xb b) ∈ R.S.A.X.PObj.smoothSet :=
  (congrArg (· ∈ R.S.A.X.PObj.smoothSet) (𝔰.ptb_u₀ b)).mpr (FaceSetup.pathPtb_mem_smooth 𝔰.G 𝔰.Λ 𝔰.γ b 0)

section Own

variable (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : IsSection R.S.A.P R.F)

/-- **The own germ**: the germ of the compatible charts at `x`, with the parts `F.xb`. -/
def own : PartGerm R.S.A R.F x 𝔰.F.xb fun _ : CylPt (𝔰.F.T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp (Fin 𝔰.N) :=
  letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  FaceSetup.pathGerm 𝔰.G 𝔰.Λ 𝔰.γ 𝔰.parts ha hs 𝔰.cylInj 0 𝔰.pt_u₀ 𝔰.ptb_u₀

theorem own_toVarGerm : (𝔰.own ha hs).toVarGerm = 𝔰.F.germShift 𝔰.G 𝔰.Λ 𝔰.u₀_mem 𝔰.u₀_smooth 𝔰.pt_u₀ 𝔰.ptb_u₀ :=
  letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  FaceSetup.toVarGerm_pathGerm 𝔰.G 𝔰.Λ 𝔰.γ 𝔰.parts ha hs 𝔰.cylInj 0 𝔰.pt_u₀ 𝔰.ptb_u₀

/-- The parts of the own germ are the floors. -/
theorem own_isFloorGerm (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z) : IsFloorGerm hv hu M 𝔰.F.T 𝔰.F.Tb (𝔰.own ha hs).toVarGerm 𝔰.bv 𝔰.bu := by
  obtain ⟨g⟩ := 𝔰.F.nonempty_iso_center
  exact FaceSetup.isFloorGerm_pathGerm_zero 𝔰.G hv hu nv nu M 𝔰.Λ 𝔰.γ 𝔰.low 𝔰.upp 𝔰.all 𝔰.parts ha hs 𝔰.cylInj 𝔰.vanish 0 𝔰.pt_u₀ 𝔰.ptb_u₀ ⟨𝔰.𝔠.Φ.trans g⟩

variable (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) {hyb' : ∀ b, R.S.A.X.PObj.levelVal 1 (𝔰.F.xb b) ∈ R.S.A.X.PObj.smoothSet}

theorem center_mem : 𝔰.F.X.center + 𝔰.F.X.ins 0 𝔰.u₀ ∈ 𝔰.F.X.O := 𝔰.γ.center_add_mem _

/-- The conditions on the form `ρ'`: it is `0` exactly on the variations of the own germ, and it is not positive on the inward vectors. -/
theorem out_spec : (∀ t, 𝔰.F.outAt 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm ha hs) hys t = 0 ↔ ∃ w, (𝔰.own ha hs).dg hys w = t) ∧
    ∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥((𝔰.own ha hs).point hys).T), t.1 = chartVec (𝔰.own ha hs).c.isChart α.1 → 0 < 𝔰.F.outAt 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm ha hs) hys t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1 :=
  FaceSetup.outAt_own 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm ha hs) 𝔰.center_mem 𝔰.top

/-- The variations of the parts are `0` where the variation of the building is `0`. -/
theorem own_dgb_eq_zero (hyb' : ∀ b, R.S.A.X.PObj.levelVal 1 (𝔰.F.xb b) ∈ R.S.A.X.PObj.smoothSet) (w : (𝔰.own ha hs).V 0) (h : (𝔰.own ha hs).dg hys w = 0) (b : 𝔰.𝒥) : (𝔰.own ha hs).dgb hyb' b w = 0 :=
  𝔰.F.dgb_eq_zero 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm ha hs) hys hyb' w h b

/-! ## 5. The change from another floor germ -/

variable {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝒥' : Type} [Fintype 𝒥'] {xb : 𝒥' → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Y : Type} {G₁ : Y → ScBanach} {𝔤 : PartGerm R.S.A R.F x xb G₁} {bv' bu' : 𝒥'}
  {hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet} {ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ}

/-- **The change from a floor germ `𝔤` at `x` to the own germ**, for each form `ρ` whose kernel are the variations of `𝔤` and which is not positive on the inward vectors. -/
theorem nonempty_change (hg : IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv' bu') (hρ : ∀ t, ρ t = 0 ↔ ∃ w, 𝔤.dg hys w = t)
    (hin : ∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1) :
    Nonempty (GermChange 𝔤 (𝔰.own ha hs) hys hyb hyb' ρ (𝔰.F.outAt 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm ha hs) hys) bu' bv' 𝔰.bu 𝔰.bv) :=
  FaceSetup.nonempty_germChange 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm ha hs) hys hyb hyb' 𝔰.γ 𝔰.u₀_eq 𝔰.top hg (𝔰.own_isFloorGerm ha hs hg.nv hg.nu) hρ hin

variable [ParacompactSpace ((Fin 1 → ℝ) × R.S.A.Obj)] [ParacompactSpace (pullbackSpace R.S.A.P (Prod.snd : (Fin 1 → ℝ) × R.S.A.Obj → R.S.A.Obj))]

omit hs in
/-- **The variations of the parts are independent for the own germ**, if they are for some floor germ `𝔤` at `x`. -/
theorem own_onto (hbump : R.S.A.X.PObj.AdmitsBumpFunctions) (hf : R.S.A.B.IsScFredholmSection R.F) (hg : IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv' bu') (Δ : GermChange 𝔤 (𝔰.own ha hf.isScSmooth.1) hys hyb hyb' ρ (𝔰.F.outAt 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm ha hf.isScSmooth.1) hys) bu' bv' 𝔰.bu 𝔰.bv) (honto : 𝔤.Onto) :
    (𝔰.own ha hf.isScSmooth.1).Onto :=
  FaceSetup.onto_own 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm ha hf.isScSmooth.1) Δ 𝔰.γ 𝔰.cylInj 𝔰.vanish 𝔰.cylHol ha hbump hf 𝔰.u₀_eq hg 𝔰.all honto

set_option maxHeartbeats 1000000 in
omit hs in
/-- **The operators along the own germ** which correspond to related operators along a floor germ `𝔤`: `FaceSetup.exists_related_own` for the system `𝔰`. -/
theorem exists_related (hbump : R.S.A.X.PObj.AdmitsBumpFunctions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) (hg : IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv' bu')
    (Δ : GermChange 𝔤 (𝔰.own ha hF.2.isScSmooth.1) hys hyb hyb' ρ (𝔰.F.outAt 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm ha hF.2.isScSmooth.1) hys) bu' bv' 𝔰.bu 𝔰.bv) (honto : 𝔤.Onto) (hρ : ∀ t, ρ t = 0 ↔ ∃ w, 𝔤.dg hys w = t) (k0 : ∀ w, 𝔤.dg hys w = 0 → ∀ b, 𝔤.dgb hyb b w = 0)
    {S : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K} (hS : S ∈ (𝔤.point hys).linSet R.F) {Sb : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K} (hSb : ∀ b, Sb b ∈ (𝔤.pointb hyb b).linSet R.F) (hrel : (𝔤.blockData hys hyb honto ρ hρ k0).Related S (ContinuousLinearMap.piMap Sb)) :
    ∃ (S' : ↥((𝔰.own ha hF.2.isScSmooth.1).point hys).T →L[ℝ] ↥((𝔰.own ha hF.2.isScSmooth.1).point hys).K) (Sb' : ∀ b, ↥((𝔰.own ha hF.2.isScSmooth.1).pointb hyb' b).T →L[ℝ] ↥((𝔰.own ha hF.2.isScSmooth.1).pointb hyb' b).K),
      S' ∈ ((𝔰.own ha hF.2.isScSmooth.1).point hys).linSet R.F ∧ (∀ b, Sb' b ∈ ((𝔰.own ha hF.2.isScSmooth.1).pointb hyb' b).linSet R.F) ∧
      (∀ t, S (((𝔰.own ha hF.2.isScSmooth.1).point hys).transferT (𝔤.point hys) t) = ((𝔰.own ha hF.2.isScSmooth.1).point hys).transferK (𝔤.point hys) (S' t)) ∧ (∀ t, Sb bu' (Δ.Tu t) = Δ.Ku (Sb' 𝔰.bu t)) ∧ (∀ t, Sb bv' (Δ.Tv t) = Δ.Kv (Sb' 𝔰.bv t)) ∧
      ((𝔰.own ha hF.2.isScSmooth.1).blockData hys hyb' (𝔰.own_onto ha hys hbump hF.2 hg Δ honto) (𝔰.F.outAt 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm ha hF.2.isScSmooth.1) hys) (𝔰.out_spec ha hF.2.isScSmooth.1 hys).1 (𝔰.own_dgb_eq_zero ha hF.2.isScSmooth.1 hys hyb')).Related S' (ContinuousLinearMap.piMap Sb') :=
  FaceSetup.exists_related_own 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm ha hF.2.isScSmooth.1) Δ 𝔰.γ 𝔰.cylInj 𝔰.vanish 𝔰.cylHol ha hbump hF hsec 𝔰.u₀_eq hg 𝔰.ne 𝔰.all hS hSb hrel

end Own

/-! ## 6. The other choices over the same chart -/

instance isEmpty_floorNode : IsEmpty (FloorNode 𝔰.F.T.i.X.B) := 𝔰.𝔠.noNode

/-- There is one interface. -/
@[reducible] def uniqueUpper (i : Bool) : Unique {k // 𝔰.F.T.i.X.isUpper k = i} := ChartData.uniqueUpper 𝔰.F.T.i.X 𝔰.𝔠.top i

attribute [instance] GermSetup.uniqueUpper

/-- **All choices before the point near the face exist over the chart `F.T` of the same system.** -/
theorem exists_germData (hn : 2 ≤ n) (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) :
    ∃ (𝔣 : GermFace 𝔰.𝔠 hys hF) (𝔫 : GermNeck 𝔰.𝔠 𝔣.𝒜), Nonempty (GermFamily 𝔫) ∧ Nonempty (GermData 𝔫) := 𝔰.𝔠.exists_germData_family hn ha hF hys

end GermSetup

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["onto_back", "onto_own", "outAt_own", "GermSetup", "mk", "rec", "recOn", "casesOn", "nonempty_germSetup", "own", "own_toVarGerm", "own_isFloorGerm", "out_spec", "own_dgb_eq_zero", "nonempty_change", "own_onto", "exists_related", "exists_germData", "pt_u₀", "ptb_u₀", "center_mem"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
