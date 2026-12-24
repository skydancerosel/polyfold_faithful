import GWMemoir.G3D5
import GWMemoir.G3D6
import GWMemoir.G3F2
import GWMemoir.G2G2

/-!
# The signed weight of the constant maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 and Theorems 1.12, 4.6;
2021 book, Theorem 15.4.1 (pp. 701-702), for the null-homotopic stable maps of genus `1` with one
marked point into `E / Λ`, `dim E = 2`, and the perturbation `t β b`, `b = g3Br`.

* `g3d_sheet_loc`: in a reading the constant maps on `T_τ` are `e ↦ (τ, e + λ)`, `λ` fixed.
* `g3d_or_comp`: the orientation carried by the composite of a reading and the inclusion of a chart.
* **`g3d_frWt_sigma`**: the signed weight at a constant map on the model of a family of charts.
* `G3dCx`: an orientation is the complex one at the constant maps; `g3dCx_g2fOr`: so is the natural
  orientation.
* **`g3Br_frWt`**: for an orientation of `∂̄_{J₀}` as in `G3dCx` and an orthonormal basis
  `(b₀, J₀ b₀)` of `E`, the signed weight of the frame `(b₀, J₀ b₀)` of the sheet of the
  constant maps on `T_{τs}`
  is `-2/24`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. The constant maps in a reading -/

/-- A continuous function on a preconnected set with values in a countable set is constant. -/
theorem g3d_const_of_countable {T M : Type*} [TopologicalSpace T] [MetricSpace M] {s : Set T}
    (hs : IsPreconnected s) {f : T → M} (hf : ContinuousOn f s) {C : Set M} (hC : C.Countable)
    (hm : MapsTo f s C) {x y : T} (hx : x ∈ s) (hy : y ∈ s) : f y = f x := by
  by_contra h
  have hd : 0 < dist (f y) (f x) := dist_pos.2 h
  let g : T → ℝ := fun t => dist (f t) (f x)
  have hg : ContinuousOn g s := (continuous_id.dist continuous_const).comp_continuousOn hf
  have h1 : Icc 0 (dist (f y) (f x)) ⊆ g '' s :=
    (hs.image g hg).Icc_subset ⟨x, hx, dist_self _⟩ ⟨y, hy, rfl⟩
  have h2 : (g '' s).Countable := by
    refine (hC.image fun m => dist m (f x)).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨f t, hm ht, rfl⟩
  have h3 := Cardinal.le_aleph0_iff_set_countable.2 (h2.mono h1)
  rw [Cardinal.mk_Icc_real hd] at h3
  exact absurd h3 (not_le.2 Cardinal.aleph0_lt_continuum)

section Loc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : ScBanach} {R : Y 0 →ₗ[ℝ] (G1yaT → E)}

/-- **The constant maps in a reading**: if `F(z) = (τ(z), θ(z))` with `θ(z)` a constant map with
value in `z + Λ` and `τ(z)` in the orbit of a fixed shape, `F` continuous, then near `e`
`F(z) = F(e) + (0, z - e)`. -/
theorem g3d_sheet_loc (hY : G2bRd Y 3 R) (L : TorusLattice E) {F : E → g2b_dom Y} {e : E}
    {O : Set E} (hO : IsOpen O) (he : e ∈ O) (hF : ContinuousOn F O) {τs : G1ybSh}
    (hsh : ∀ z ∈ O, ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, A • τs = g2fsh (F z))
    (hc : ∀ z ∈ O, ∃ θ : E, R (F z).1.2 = (fun _ => θ) ∧ torusPi L θ = torusPi L z) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ Metric.ball e ρ ⊆ O ∧ ∀ z ∈ Metric.ball e ρ,
      ((F z).1 - (F e).1 : ℂ × Y 0) = ((0 : ℂ), hY.cst 0 (z - e)) := by
  have hF1 : ContinuousOn (fun z => (F z).1.1) O :=
    (continuous_fst.comp continuous_subtype_val).comp_continuousOn hF
  have hF2 : ContinuousOn (fun z => (F z).1.2) O :=
    (continuous_snd.comp continuous_subtype_val).comp_continuousOn hF
  let θ : E → E := fun z => hY.ev 0 0 (F z).1.2 - z
  have hθ : ContinuousOn θ O := ((hY.ev 0 0).continuous.comp_continuousOn hF2).sub continuousOn_id
  have hev : ∀ z ∈ O, R (F z).1.2 = (fun _ => hY.ev 0 0 (F z).1.2) ∧ θ z ∈ L.Λ := by
    intro z hz
    obtain ⟨a, h1, h2⟩ := hc z hz
    have h3 : hY.ev 0 0 (F z).1.2 = a := by
      rw [G2bRd.ev_apply, Y.toBase_zero]
      exact congrFun h1 0
    refine ⟨by rw [h3]; exact h1, ?_⟩
    change hY.ev 0 0 (F z).1.2 - z ∈ L.Λ
    rw [h3]
    exact (g3e_pi_eq_iff L).1 h2
  have h1 : ∀ᶠ z in 𝓝 e, z ∈ O ∧ dist (θ z) (θ e) < 1 :=
    Filter.Eventually.and (hO.mem_nhds he) ((hθ.continuousAt (hO.mem_nhds he)).eventually
      (Metric.ball_mem_nhds _ one_pos))
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨min ρ (1 / 4), lt_min hρ (by norm_num), min_le_right _ _,
    fun z hz => (hb z (Metric.ball_subset_ball (min_le_left _ _) hz)).1, fun z hz => ?_⟩
  have hz1 := hb z (Metric.ball_subset_ball (min_le_left _ _) hz)
  have hcount : (range fun A : Matrix.SpecialLinearGroup (Fin 2) ℤ => (A • τs).1).Countable := by
    have : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
      inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
    have : Countable (Matrix.SpecialLinearGroup (Fin 2) ℤ) := Subtype.countable
    exact countable_range _
  have h2 : (F z).1.1 = (F e).1.1 := by
    refine g3d_const_of_countable (s := Metric.ball e ρ) (f := fun z => (F z).1.1)
      (convex_ball e ρ).isPreconnected
      (hF1.mono fun w hw => (hb w hw).1) hcount (fun w hw => ?_) (Metric.mem_ball_self hρ)
      (Metric.ball_subset_ball (min_le_left _ _) hz)
    obtain ⟨A, hA⟩ := hsh w (hb w hw).1
    exact ⟨A, congrArg (fun τ : G1ybSh => τ.1) hA⟩
  have h3 : θ z = θ e := by
    by_contra h
    have h4 := L.sep _ (L.Λ.sub_mem (hev z hz1.1).2 (hev e he).2) (sub_ne_zero.2 h)
    have h5 := hz1.2
    rw [dist_eq_norm] at h5
    linarith
  refine Prod.ext (sub_eq_zero.2 h2) (hY.inj ?_)
  change R ((F z).1.2 - (F e).1.2) = R (hY.cst 0 (z - e))
  have h6 := hY.cst_rd 0 (z - e)
  rw [Y.toBase_zero] at h6
  rw [map_sub, h6, (hev z hz1.1).1, (hev e he).1]
  funext s
  change hY.ev 0 0 (F z).1.2 - hY.ev 0 0 (F e).1.2 = z - e
  have h7 : hY.ev 0 0 (F z).1.2 - z = hY.ev 0 0 (F e).1.2 - e := h3
  rw [sub_eq_sub_iff_add_eq_add] at h7 ⊢
  rw [h7, add_comm]

end Loc

/-! ## 2. The orientation carried by a composite reading -/

section Comp

universe u v u' v' u'' v''

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {X' : Type u'} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type v'} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})] {B' : StrongBundle PX' P'}
  {X'' : Type u''} [TopologicalSpace X''] [T2Space X''] [ParacompactSpace X'']
  {PX'' : MPolyfold X''}
  {Y'' : Type v''} [TopologicalSpace Y''] [T2Space Y''] [ParacompactSpace Y''] {P'' : Y'' → X''}
  [∀ x, AddCommGroup (P'' ⁻¹' {x})] [∀ x, Module ℝ (P'' ⁻¹' {x})] {B'' : StrongBundle PX'' P''}
  {f : X → Y} {f' : X' → Y'} {f'' : X'' → Y''} {U₁ U : Set X} {U₁' : Set X'} {U' : Set X''}

/-- **The orientation carried by `M ∘ S⁻¹`**: if `o` at `S(a)` read by `S` is carried by `M` from
`o'`, then `o` is carried by `M ∘ S⁻¹` from an orientation with the same properties as `o'`. -/
theorem g3d_or_comp (S : StrongBundle.LocalIso B B' U₁ U₁')
    (M : StrongBundle.LocalIso B B'' U U') (hf : B.IsScFredholmSection f)
    (hf' : B'.IsScFredholmSection f') (hf'' : B''.IsScFredholmSection f'')
    (hS : EqOn f (S.Ψ ∘ f' ∘ S.ϕ) U₁) (hS' : EqOn f' (S.symm.Ψ ∘ f ∘ S.symm.ϕ) U₁')
    (hM : EqOn f (M.Ψ ∘ f'' ∘ M.ϕ) U)
    (hN : EqOn f' ((S.symm.trans M).Ψ ∘ f'' ∘ (S.symm.trans M).ϕ) (U₁' ∩ S.symm.ϕ ⁻¹' U))
    (hsec : B.HasScPlusSectionsThrough) (hsec' : B'.HasScPlusSectionsThrough)
    (hsec'' : B''.HasScPlusSectionsThrough) {a : X} (ha₁ : a ∈ U₁) (ha : a ∈ U)
    (has : a ∈ PX.smoothSet) (hbs : S.ϕ a ∈ PX'.smoothSet)
    (hb : S.ϕ a ∈ U₁' ∩ S.symm.ϕ ⁻¹' U) (o : Orx f' hf' (S.ϕ a) hbs)
    (Q : ∀ (x : X'') (hx : x ∈ PX''.smoothSet), Orx f'' hf'' x hx → Prop)
    {o' : Orx f'' hf'' (M.ϕ a) ((M.mem_smoothSet_iff ha).1 has)} (hQ : Q _ _ o')
    (ho : S.orxVia hf hf' hS hsec hsec' ha₁ has o = M.orxVia hf hf'' hM hsec hsec'' ha has o') :
    ∃ o'', Q _ (((S.symm.trans M).mem_smoothSet_iff hb).1 hbs) o'' ∧
      o = (S.symm.trans M).orxVia hf' hf'' hN hsec' hsec'' hb hbs o'' := by
  have hg : S.symm.ϕ (S.ϕ a) = a := S.base.left_inv a ha₁
  have hx : (S.symm.trans M).ϕ (S.ϕ a) = M.ϕ a := congrArg M.ϕ hg
  have h1 := DFunLike.congr_fun (StrongBundle.LocalIso.orxViaAt_triangle (L := M) (L₂ := S.symm)
    (N := S.symm.trans M) hf' hf hf'' hM hS' hN hsec' hsec hsec'' hb.1 hb hbs hg ha rfl hx
    ⟨univ, isOpen_univ, mem_univ _, fun _ _ => rfl, fun _ _ => rfl⟩) o'
  have h2 := DFunLike.congr_fun (S.orxViaAt_symm hf hf' hS hS' hsec hsec' ha₁ has rfl hg)
    (M.orxVia hf hf'' hM hsec hsec'' ha has o')
  have h3 : o = (S.symm.trans M).orxViaAt hf' hf'' hN hsec' hsec'' hb hbs hx o' := by
    refine Eq.trans ?_ h1
    refine Eq.trans ?_ h2.symm
    rw [← ho]
    exact (Equiv.symm_apply_apply (S.orxVia hf hf' hS hsec hsec' ha₁ has) o).symm
  have key : ∀ (x : X'') (e : (S.symm.trans M).ϕ (S.ϕ a) = x)
      (o' : Orx f'' hf'' x ((S.symm.trans M).mem_smoothSet_of_ϕ_eq hb hbs e)), Q _ _ o' →
      o = (S.symm.trans M).orxViaAt hf' hf'' hN hsec' hsec'' hb hbs e o' →
      ∃ o'', Q _ (((S.symm.trans M).mem_smoothSet_iff hb).1 hbs) o'' ∧
        o = (S.symm.trans M).orxVia hf' hf'' hN hsec' hsec'' hb hbs o'' := by
    rintro _ rfl o' h h'
    exact ⟨o', h, h'⟩
  exact key _ hx o' hQ h3

end Comp

/-! ## 3. The frame of the sheet in a reading -/

open Neck

section Read

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) (J : AlmostComplexStructure E E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "KK" => g1ya_K S j hD hS hF hδ0 hβ hc0 hc1
local notation "XK" => g1za_XK J S j h0 hmono hS hF hβ hc1
local notation "RK" => g2b_rdK S j hD hS hF hδ0 hβ hc0 hc1
local notation "RX" => g2b_rdX J S j (h0 := h0) (hmono := hmono) F hS hF hβ hc0 hc1
local notation "GK" => g2b_GK S j hD hS hF hδ0 hβ hc0 hc1
local notation "FAM" => gwIsoFT_fam J S j δ h0 hmono hS hF hβ
local notation "UU" => g2b_dom (KK)
local notation "hU" => relOpen_of_isOpen (g2b_isOpen_dom (Y := KK))
local notation "u0" => g2b_o0 S j hD hS hF hδ0 hβ hc0 hc1
local notation "BB" => LocalBundle.bundle (XK) hU u0
local notation "RD" => G2fRd L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1

variable {L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1}
variable {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0))}
  {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}
  {Ψ : (gwSub Ob hfin).Uniformizer} {C : G2dCh Ψ (gwIsoFT_fam J S j δ h0 hmono hS hF hβ)}

/-- **The point `(τ, w)` of a reading at a constant map `x` with domain `T_{τs}`**: `τ` is in the
orbit of `τs` and `w` is a constant map with value over `x`. -/
theorem g3d_read_pt {U : Set Ψ.O} {U' : Set UU} {M : StrongBundle.LocalIso C.data.B (BB) U U'}
    (hM : (RD) C M) {g : ∀ q, C.data.rep.L q} (hg : G2dCR C (torusJ L J₀ hsq) g) {q : Ψ.O}
    (hq : q ∈ U) (hq0 : g q = 0) {x : TorusQ L} (hx : (Ψ.obj q).1.u = fun _ => x) {τs : G1ybSh}
    (hτ : Nonempty ((g1yb_surf τs).Iso (Ψ.obj q).1.dom)) :
    (∃ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, A • τs = g2fsh (M.ϕ q)) ∧
      ∃ θ : E, (GK) (M.ϕ q).1.2 = (fun _ => θ) ∧ torusPi L θ = x := by
  obtain ⟨θ, hθ⟩ := g2fRd_const L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1 hg hM hq hq0
  obtain ⟨⟨α, α', f⟩, h1, h2, -⟩ := hM.rel q hq
  change α = _ at h1
  change α' = _ at h2
  subst h1 h2
  obtain ⟨g'⟩ := hτ
  refine ⟨⟨_, g1yb_mat_smul (g'.trans f.φ)⟩, θ, hθ, ?_⟩
  obtain ⟨z⟩ : Nonempty (Ψ.obj q).1.dom.S := ⟨f.φ.φ.toEquiv.symm (0 : G1yaT)⟩
  have h3 := (f.comm z).trans (congrFun hx z)
  refine Eq.trans ?_ h3
  change _ = torusPi L ((GK) (M.ϕ q).1.2 _)
  rw [hθ]

/-- **The complex orientation at a constant map**, in a reading. -/
theorem g3d_cx_read {g : ∀ q, C.data.rep.L q} (hb : Ψ.P.AdmitsBumpFunctions)
    (hft : C.data.B.IsScFredholmSectionTame fun q => C.data.lift q (g q))
    {o : ∀ x (hx : x ∈ Ψ.P.smoothSet),
      Orx (fun q => C.data.lift q (g q)) hft.toIsScFredholmSection x hx} {q : Ψ.O}
    (h : G2fComplexAt L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1 hb hft o q)
    (hJ : ∀ x, J₀ (J₀ x) = -x) (hs : q ∈ Ψ.P.smoothSet) {U : Set Ψ.O} {U' : Set UU}
    {M : StrongBundle.LocalIso C.data.B (BB) U U'} (hM : (RD) C M)
    (hE : EqOn (fun q => C.data.lift q (g q))
      (M.Ψ ∘ LocalBundle.sec (U := UU) (g2b_sec (RK) (RX) J₀) ∘ M.ϕ) U) (hq : q ∈ U) :
    ∃ o', G2fCxAt (RK) (RX) hJ (u0)
        (g2f_std_fred J hsq S j hD F hS hF hδ0 hβ hc0 hc1).toIsScFredholmSection
        (g2f_std_bump S j hD hS hF hδ0 hβ hc0 hc1).hasScPlusSectionsThrough
        ((M.mem_smoothSet_iff hq).1 hs) o' ∧
      o q hs = M.orxVia hft.toIsScFredholmSection
        (g2f_std_fred J hsq S j hD F hS hF hδ0 hβ hc0 hc1).toIsScFredholmSection hE
        hb.hasScPlusSectionsThrough
        (g2f_std_bump S j hD hS hF hδ0 hβ hc0 hc1).hasScPlusSectionsThrough hq hs o' :=
  h hs U U' M hM hE hq

end Read

/-! ## 4. The signed weight on the model of a family of charts -/

section Model

open Polyfold.StrongPolyfoldBundle Polyfold.StrongBundle Polyfold.SBLocalization Linearization15
open Polyfold.EpGroupoid MPolyfold

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : TorusLattice E} [Fact L.Cocompact]
  {om : SymplecticForm E (TorusQ L)} {m k₀ : ℕ} {δ : ℝ} {J : AlmostComplexStructure E (TorusQ L)}
  {C : GroupoidalCategory.{1}} {κ : Type} [Countable κ] {Φ : κ → C.Uniformizer}
  [∀ i, Nonempty (Φ i).O] {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
  [T2Space Λ] {I : G1ycInv Φ Λ}
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)] {D : ∀ i, GwIsoBunData (Φ i) (F i)} {T : G2cCocycle D}
  (hH : G2cData I T)
  {Lb : StableMapLabel om m k₀ δ C} {g : ∀ i q, (D i).rep.L q} (hs : G2cSec Lb J T g)
  (k' : ℕ) (δ' : ℝ) (hft : ∀ i, (D i).B.IsScFredholmSectionTame (g2fS g i))
  (hb : ∀ i, (Φ i).P.AdmitsBumpFunctions)

local notation "MM" => g2fMX hH
local notation "FF" => g2fFF hH hs k' δ'
local notation "FT" => g2fFF_tame hH hs k' δ' hft
local notation "MB" => g2fMX_bump hH hb

variable {Y Z : ScBanach} {R : Y 0 →ₗ[ℝ] (G1yaT → E)} {S : Z 0 →ₗ[ℝ] (G1yaT → E)}
  (hY : G2bRd Y 3 R) (hZ : G2bRd Z 2 S) {J₀ : E →L[ℝ] E} (hJ : ∀ x, J₀ (J₀ x) = -x)
  (u₀ : g2b_dom Y)

local notation "BB" => LocalBundle.bundle Z (relOpen_of_isOpen (g2b_isOpen_dom (Y := Y))) u₀
local notation "SEC" => LocalBundle.sec (U := g2b_dom Y) (g2b_sec hY hZ J₀)

include hJ in
/-- **The signed weight at a constant map, on the model.**  Let `M` be a reading of the bundle over
the chart `O_i` near `q` with values in the bundle of `(τ, w) ↦ D_τ w`, let the orientation `oo` be
at `q` carried by `M` from the complex one, let `Λ` be represented over `V ∋ q` by sc⁺-sections
`s_j` which `M` reads as `r κ_τ(t) conj(br τ l) e₀`, and let a sheet `s` of constant maps be read as
`z ↦ M(q) + (0, z - e)` near `e`.  Then the frame of the sheet for the orthonormal basis
`(b₀, J₀ b₀)` of `E`, `dim E = 2`, has the signed weight `-Λ(f(q))`. -/
theorem g3d_frWt_sigma {Lm : (MM).W → ℚ≥0}
    {oo : ∀ x (hx : x ∈ (MM).X.PObj.smoothSet), Orx (FF) (FT).toIsScFredholmSection x hx}
    {TT : (MM).Obj → (MM).X.PObj.OrTangent →₀ ℚ}
    (hT : IsCanonicalFor (A := MM) Lm (FT).toIsScFredholmSection
      (MB).hasScPlusSectionsThrough oo 2 TT)
    {i : G2cIx Φ} {q : (Φ i.1).O} (hq : q ∈ (Φ i.1).P.smoothSet)
    (hpos : 0 < Lm (FF (g3cMk hH i q)))
    {Zs Ws : Set (MM).Obj} (hWs : IsOpen Ws) (hyW : g3cMk hH i q ∈ Ws) (hyZ : g3cMk hH i q ∈ Zs)
    {w : ℚ} (hΘ : ∀ z ∈ Ws, (Lm (FF z) : ℚ) = Zs.indicator (fun _ => w) z)
    {V : Set (Φ i.1).O} (hV : IsOpen V) (hqV : q ∈ V) {k : ℕ}
    {s : Fin k → (Φ i.1).O → (D i.1).K} {σ : Fin k → ℚ≥0}
    (hrep : IsLocalRepOn (MM) Lm (Sigma.mk (ULift.up i) '' V) (fun l => g3cBr hH i (s l)) σ)
    (hf' : (BB).IsScFredholmSection SEC) (hsec' : (BB).HasScPlusSectionsThrough)
    {U : Set (Φ i.1).O} {U' : Set (g2b_dom Y)} (M : StrongBundle.LocalIso (D i.1).B (BB) U U')
    (hM : EqOn (g2fS g i.1) (M.Ψ ∘ SEC ∘ M.ϕ) U) (hU : q ∈ U)
    {o' : Orx SEC hf' (M.ϕ q) ((M.mem_smoothSet_iff hU).1 hq)}
    (ho' : G2fCxAt hY hZ hJ u₀ hf' hsec' ((M.mem_smoothSet_iff hU).1 hq) o')
    (hoo : g2fMRs hH hs k' δ' hft hb i oo q hq = M.orxVia (hft i.1).toIsScFredholmSection hf' hM
      (hb i.1).hasScPlusSectionsThrough hsec' hU hq o')
    (N : G3Num) {e₀ : E} (he₀ : e₀ ≠ 0) {r₀ : ℝ} (hr : r₀ ≠ 0) {V₁ : Set (Φ i.1).O}
    (hV₁ : IsOpen V₁) (hqV₁ : q ∈ V₁)
    (hval : ∀ j, ∀ q' ∈ U ∩ (V ∩ V₁), ∃ l, ∀ t, S (M.Φ (s j q')).2 t =
      (r₀ * N.kap (g2fsh (M.ϕ q')) t) • g2d_mul J₀ (conj (N.br (g2fsh (M.ϕ q')) l)) e₀)
    (hbr : ∃ l, N.br (g2fsh (M.ϕ q)) l = 0) (hE : finrank ℝ E = 2)
    {sh : TorusQ L → (MM).Obj} {r : (MM).Obj → TorusQ L} {n : ℕ} (Sh : G3eSec (MM).X L n sh r)
    {s₀ : TorusQ L → (Φ i.1).O} (hsc : Continuous s₀) (hsh : ∀ x, sh x = g3cMk hH i (s₀ x))
    {e : E} (heq : s₀ (torusPi L e) = q)
    (hloc : ∀ O : Set E, IsOpen O → e ∈ O → O ⊆ (fun z => s₀ (torusPi L z)) ⁻¹' U →
      ∃ ρ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ Metric.ball e ρ ⊆ O ∧ ∀ z ∈ Metric.ball e ρ,
        ((M.ϕ (s₀ (torusPi L z))).1 - (M.ϕ (s₀ (torusPi L e))).1 : ℂ × Y 0) =
          ((0 : ℂ), hY.cst 0 (z - e)))
    (b : OrthonormalBasis (Fin 2) ℝ E) (hb1 : b 1 = J₀ (b 0)) :
    G1WLat.frWt (TT (g3cMk hH i q)) (Sh.fr b e) = -((Lm (FF (g3cMk hH i q)) : ℚ) : ℝ) := by
  let Lt := (g2fSg hH i).symm.trans M
  have hS' : EqOn (FF) ((g2fSg hH i).symm.Ψ ∘ g2fS g i.1 ∘ (g2fSg hH i).symm.ϕ)
      (range (Sigma.mk (ULift.up i))) :=
    p1zbSg_eqOn' (fun i : ULift.{1} (G2cIx Φ) => (D i.down.1).B)
      (fun _ => Classical.arbitrary _) (g2fFF_eq hH hs k' δ') (ULift.up i)
  have hgq : ∀ q', (g2fSg hH i).symm.ϕ (g3cMk hH i q') = q' := fun q' =>
    (g2fSg hH i).base.left_inv q' (mem_univ _)
  have hLt : ∀ q', Lt.ϕ (g3cMk hH i q') = M.ϕ q' := fun q' => congrArg M.ϕ (hgq q')
  have hmU : ∀ q' ∈ U, g3cMk hH i q' ∈
      range (Sigma.mk (ULift.up i)) ∩ (g2fSg hH i).symm.ϕ ⁻¹' U := fun q' h =>
    ⟨mem_range_self _, show (g2fSg hH i).symm.ϕ (g3cMk hH i q') ∈ U from (hgq q').symm ▸ h⟩
  have hys : g3cMk hH i q ∈ (MM).X.PObj.smoothSet :=
    ((g2fSg hH i).mem_smoothSet_iff (mem_univ q)).1 hq
  have hN : EqOn (FF) (Lt.Ψ ∘ SEC ∘ Lt.ϕ)
      (range (Sigma.mk (ULift.up i)) ∩ (g2fSg hH i).symm.ϕ ⁻¹' U) := fun z hz =>
    (hS' hz.1).trans (congrArg (g2fSg hH i).symm.Ψ (hM hz.2))
  obtain ⟨o'', ho'', hoo'⟩ := g3d_or_comp (g2fSg hH i) M (hft i.1).toIsScFredholmSection
    (FT).toIsScFredholmSection hf' (g2fSg_eqOn hH hs k' δ' i) hS' hM hN
    (hb i.1).hasScPlusSectionsThrough (MB).hasScPlusSectionsThrough hsec' (mem_univ q) hU hq hys
    (hmU q hU) (oo _ hys) (fun x hx o => G2fCxAt hY hZ hJ u₀ hf' hsec' hx o) ho' hoo
  have hsupp : g3cMk hH i q ∈ EpGroupoid.supp fun z => (Lm (FF z) : ℚ) := by
    change (0 : ℚ) < (Lm (FF (g3cMk hH i q)) : ℚ)
    exact_mod_cast hpos
  have hval' : ∀ (j : Fin k) (q' : (Φ i.1).O), (g2fSg hH i).symm.ϕ (g3cMk hH i q') ∈ U → q' ∈ V →
      q' ∈ V₁ → ∃ l, ∀ t, S (Lt.Φ (g3cBr hH i (s j) (g3cMk hH i q'))).2 t =
        (r₀ * N.kap (g2fsh (Lt.ϕ (g3cMk hH i q'))) t) •
          g2d_mul J₀ (conj (N.br (g2fsh (Lt.ϕ (g3cMk hH i q'))) l)) e₀ := by
    intro j q' h1 h2 h3
    obtain ⟨l, hl⟩ := hval j q' ⟨(hgq q') ▸ h1, h2, h3⟩
    have h4 : Lt.Φ (g3cBr hH i (s j) (g3cMk hH i q')) = M.Φ (s j q') :=
      congrArg M.Φ ((congrArg (g2fSg hH i).Ψ (g3cBr_mk hH i (s j) q')).trans
        ((g2fSg hH i).zero.left_inv (s j q') (mem_univ _)))
    exact ⟨l, fun t => (congrArg (fun w => S w.2 t) h4).trans ((hl t).trans
      (congrArg (fun x => (r₀ * N.kap (g2fsh x) t) • g2d_mul J₀ (conj (N.br (g2fsh x) l)) e₀)
        (hLt q').symm))⟩
  refine g3d_frWt_mdl hY hZ hJ u₀ hT hsupp hys hWs hyW hyZ hΘ
    (isOpenMap_sigmaMk _ hV) (mem_image_of_mem _ hqV) hrep hf' hsec' Lt hN (hmU q hU) ho'' hoo' N
    he₀ hr (isOpenMap_sigmaMk _ hV₁) (mem_image_of_mem _ hqV₁) ?_ ?_ hE (b.orthonormal.ne_zero 0)
    _ ?_
  · rintro j z ⟨⟨-, hzU⟩, ⟨q', hq', rfl⟩, ⟨q'', hq'', h⟩⟩
    have h1 : (g3cMk hH i q'' : (MM).Obj) = g3cMk hH i q' := h
    have h2 : q'' = q' := (hgq q'').symm.trans ((congrArg _ h1).trans (hgq q'))
    exact hval' j q' hzU hq' (h2 ▸ hq'')
  · obtain ⟨l, hl⟩ := hbr
    exact ⟨l, by rw [hLt]; exact hl⟩
  · intro W hW hxW he hsub kk
    let c₀ := (g2b_chart u₀ Z he).restrictInter hW
    let G : E → g2b_dom Y := fun z => M.ϕ (s₀ (torusPi L z))
    have hsc' : Continuous fun z => s₀ (torusPi L z) := hsc.comp (torus_continuous_pi L)
    have hG : ContinuousOn G ((fun z => s₀ (torusPi L z)) ⁻¹' U) :=
      M.base.isScSmoothOn.continuousOn.comp hsc'.continuousOn fun z hz => hz
    have hOo := hG.isOpen_inter_preimage (M.isOpen_U.preimage hsc') c₀.φ.isOpen_source
    have hGe : Lt.ϕ (g3cMk hH i q) = G e := by
      rw [hLt]; exact congrArg M.ϕ heq.symm
    have heO : e ∈ (fun z => s₀ (torusPi L z)) ⁻¹' U ∩ G ⁻¹' c₀.φ.source := by
      refine ⟨by rw [mem_preimage, heq]; exact hU, ?_⟩
      rw [mem_preimage, ← hGe]
      exact ⟨g2b_chart_mem u₀ he, hxW⟩
    obtain ⟨ρ, hρ, hρ1, hsubO, hball⟩ := hloc _ hOo heO inter_subset_left
    let A : E →L[ℝ] (parDom ℂ Y) 0 :=
      (ContinuousLinearMap.inr ℝ ℂ (Y 0)).comp (LinearMap.toContinuousLinearMap (hY.cst 0))
    have hA : ∀ z, A z = ((0 : ℂ), hY.cst 0 z) := fun z => rfl
    have hchart : ∀ z ∈ Metric.ball e ρ, sh (torusPi L z) ∈ (Lt.transportChart c₀ hsub).φ.source ∧
        (Lt.transportChart c₀ hsub).φ (sh (torusPi L z)) = -A e + A z := by
      intro z hz
      have h1 := hsubO hz
      rw [hsh]
      refine ⟨⟨hmU _ h1.1, ?_⟩, ?_⟩
      · change Lt.ϕ (g3cMk hH i (s₀ (torusPi L z))) ∈ c₀.φ.source
        rw [hLt]; exact h1.2
      · change c₀.φ (Lt.ϕ (g3cMk hH i (s₀ (torusPi L z)))) = _
        rw [hLt]
        change ((M.ϕ (s₀ (torusPi L z))).1 - (Lt.ϕ (g3cMk hH i q)).1 : ℂ × Y 0) = _
        rw [hGe]
        refine (hball z hz).trans ?_
        rw [hA, hA, map_sub]
        refine Prod.ext ?_ ?_
        · change (0 : ℂ) = -0 + 0
          simp
        · change hY.cst 0 z - hY.cst 0 e = -hY.cst 0 e + hY.cst 0 z
          abel
    refine (Sh.chartVec_tangentMap _ hρ1 hchart (Metric.mem_ball_self hρ)
      (levelVal_g1wTVec L _ _)).trans ?_
    rw [chartVec_g1wTVec L (mem_g1wTCh L _)]
    refine (hA _).trans ?_
    match kk with
    | 0 => rfl
    | 1 => rw [hb1]; rfl

end Model

/-! ## 5. The signed weight for the branches `t β b` -/

section Aux

open Polyfold.StrongBundle Polyfold.SBLocalization Polyfold.EpGroupoid Linearization15 MPolyfold

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] (L : TorusLattice E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {δ : ℕ → ℝ} {hmono : StrictMono δ} (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  (X : G2gAux E hδ0.le hmono) [Fact L.Cocompact] (N : G3Num) {e₀ : E} (k' : ℕ) (δ' : ℝ)

local notation "CH" => g1yfCharts L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 (hδ 0) isCutoff_stdCutoff
  X.hc0 X.hc1 X.hsl
local notation "CF" => g2dFam L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 (hδ 0)
  isCutoff_stdCutoff X.hc0 X.hc1 X.hsl
local notation "GF" => g2dFamCR L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G
  X.hc0 X.hc1 X.hsl
local notation "BU" => g2fFam_bump L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 hδ X.hc0 X.hc1 X.hsl
local notation "FR" => g2fFam_fred L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G
  X.hc0 X.hc1 X.hsl fun _ => rfl
local notation "SM" => g2fSm0 L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 hδ X.hc0 X.hc1 X.hsl
local notation "BR" => g3Br L hsq hskew hδ0 hδ X N e₀
local notation "HH" => G2gAux.data L hsq hskew hδ0 hδ X
local notation "SS" => G2gAux.sec L hsq hskew hδ0 hδ X
local notation "MM" => g2fMX (G2gAux.data L hsq hskew hδ0 hδ X)
local notation "FF" => g2fFF (HH) (SS) k' δ'
local notation "SH" => g3eSheet L hsq hskew hδ0 hδ X N.τs
local notation "SHS" => g3eSheet_sec L hsq hskew hδ0 hδ X N.τs_stab
local notation "FT" => g2fFF_tame (HH) (SS) k' δ' (FR)
local notation "MB" => g2fMX_bump (HH) (BU)
local notation "RKx" => g2b_rdK X.S X.j X.hD X.hS X.hF hδ0 isCutoff_stdCutoff X.hc0 X.hc1
local notation "RXx" => g2b_rdX (g2aCst J₀ hsq) X.S X.j (h0 := hδ0.le) (hmono := hmono) X.F X.hS
  X.hF isCutoff_stdCutoff X.hc0 X.hc1
local notation "u0x" => g2b_o0 X.S X.j X.hD X.hS X.hF hδ0 isCutoff_stdCutoff X.hc0 X.hc1
local notation "F0x" => g2f_std_fred (g2aCst J₀ hsq) hsq X.S X.j X.hD X.F X.hS X.hF hδ0
  isCutoff_stdCutoff X.hc0 X.hc1
local notation "BMx" => g2f_std_bump X.S X.j X.hD X.hS X.hF hδ0 isCutoff_stdCutoff X.hc0 X.hc1

/-- **An orientation of `∂̄_{J₀}` on the points of the model is the complex one at the constant
maps**, in the readings over the charts (`G2fComplexAt`). -/
def G3dCx (oo : ∀ x (hx : x ∈ (MM).X.PObj.smoothSet),
    Orx (FF) (FT).toIsScFredholmSection x hx) : Prop :=
  ∀ (i : G2cIx (CH)), ∀ q ∈ (SM) i.1, (∃ x, (((CH) i.1).obj q).1.u = fun _ => x) →
    G2fComplexAt L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 isCutoff_stdCutoff
      X.hc0 X.hc1 (C := (CF) i.1) ((BU) i.1) ((FR) i.1)
      (g2fMRs (HH) (SS) k' δ' (FR) (BU) i oo) q

variable {L hsq hskew hδ0 hδ X k' δ'} in
/-- The property `G3dCx` at a point. -/
theorem G3dCx.at {oo : ∀ x (hx : x ∈ (MM).X.PObj.smoothSet),
    Orx (FF) (FT).toIsScFredholmSection x hx} (h : G3dCx L hsq hskew hδ0 hδ X k' δ' oo)
    (i : G2cIx (CH)) {q : ((CH) i.1).O} (hq : q ∈ (SM) i.1)
    (hx : ∃ x, (((CH) i.1).obj q).1.u = fun _ => x) :
    G2fComplexAt L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 isCutoff_stdCutoff
      X.hc0 X.hc1 (C := (CF) i.1) ((BU) i.1) ((FR) i.1)
      (g2fMRs (HH) (SS) k' δ' (FR) (BU) i oo) q := h i q hq hx

/-- The natural orientation is the complex one at the constant maps. -/
theorem g3dCx_g2fOr : G3dCx L hsq hskew hδ0 hδ X k' δ'
    (g2fOn (g2fOr L hsq hskew hδ0 hδ X k' δ') rfl (FT).toIsScFredholmSection) := by
  obtain ⟨_, h⟩ := g2fOr_complex L hsq hskew hδ0 hδ X k' δ'
  exact h

set_option maxHeartbeats 800000 in
-- the terms of the charts are large
/-- **The signed weight of the constant maps.**  Let `dim E = 2`, `e₀ ≠ 0`, `t ≠ 0`, `β` a cut-off
function for the solution set, `T` the canonical orientation of `Λ_{t β b} ∘ ∂̄_{J₀}` for an
orientation of `∂̄_{J₀}` which is the complex one at the constant maps, and `(b₀, J₀ b₀)` an
orthonormal basis of `E`.  At every constant map `π e` with domain `T_{τs}` the frame `(b₀, J₀ b₀)`
of the sheet of the constant maps has the signed weight `-2/24`. -/
theorem g3Br_frWt (he : e₀ ≠ 0) (hE : finrank ℝ E = 2) {t : ℝ} (ht : t ≠ 0) {β : G3Fn (CH)}
    {U₁ : Set (g3cZ (HH))}
    (hβ : G3Cut (HH) (X.dbar L hsq hskew hδ0 hδ k' δ').1.solutionSet U₁ β)
    {oo : ∀ x (hx : x ∈ (MM).X.PObj.smoothSet), Orx (FF) (FT).toIsScFredholmSection x hx}
    (hoo : G3dCx L hsq hskew hδ0 hδ X k' δ' oo)
    {T : (MM).Obj → (MM).X.PObj.OrTangent →₀ ℚ}
    (hT : IsCanonicalFor (A := MM) (g3cLam (HH) ((BR).smul (β.scale t)))
      (FT).toIsScFredholmSection (MB).hasScPlusSectionsThrough oo 2 T)
    (b : OrthonormalBasis (Fin 2) ℝ E) (hb : b 1 = J₀ (b 0)) (e : E) :
    G1WLat.frWt (T ((SH) (torusPi L e))) (G3eSec.fr (SHS) b e) = -(2 / 24) := by
  have hβ1 := g3f_cut_one L hsq hskew hδ0 hδ X k' δ' hβ
  have hpos := fun y => g3f_pos_iff L hsq hskew hδ0 hδ X N he k' δ' hβ1 ht y
  have hwt : ∀ y, (∃ x, (MM).X.π ((SH) x) = (MM).X.π y) →
      g3cLam (HH) ((BR).smul (β.scale t)) (FF y) = 2 / 24 := fun y h =>
    g3f_weight L hsq hskew hδ0 hδ X N he k' δ' hβ1 ht h
  obtain ⟨i, s₀, hs₀, hflat, hu, hdom⟩ : ∃ (i : G2cIx (CH)) (s₀ : TorusQ L → ((CH) i.1).O),
      (∀ x, (SH) x = g3cMk (HH) i (s₀ x)) ∧ Continuous s₀ ∧
      (∀ x, (((CH) i.1).obj (s₀ x)).1.u = fun _ => x) ∧
      ∀ x, Nonempty ((g1yb_surf N.τs).Iso (((CH) i.1).obj (s₀ x)).1.dom) := by
    have h := g3e_exists_chart L hsq hskew hδ0 hδ X N.τs
    exact ⟨h.choose, h.choose_spec.choose, fun _ => rfl, h.choose_spec.choose_spec.1.1,
      fun x => (h.choose_spec.choose_spec.2 x).1, fun x => (h.choose_spec.choose_spec.2 x).2⟩
  set q := s₀ (torusPi L e) with hqdef
  have hy : (SH) (torusPi L e) = g3cMk (HH) i q := hs₀ _
  have hg := g3d_CR L hsq hskew hδ0 hδ X i.1
  have hz0 : ∀ x, (GF) i.1 (s₀ x) = 0 := fun x =>
    (g3f_val_zero_iff L hsq hskew hδ0 hδ X i.1 (s₀ x)).2 ⟨x, hu x⟩
  have hsol : g3cCl (HH) i.1 q ∈ (X.dbar L hsq hskew hδ0 hδ k' δ').1.solutionSet :=
    g3f_cl_mem L hsq hskew hδ0 hδ X k' δ' (hz0 _)
  have hyS : ∃ x, (MM).X.π ((SH) x) = (MM).X.π (g3cMk (HH) i q) := ⟨_, congrArg _ hy⟩
  have hyp := (hpos (g3cMk (HH) i q)).2 hyS
  have hqSM : q ∈ (SM) i.1 := by
    obtain ⟨l, hl⟩ := (g3f_pos_iff_obj L hsq hskew hδ0 hδ X N k' δ' (g3cMk (HH) i q)).1 hyp
    refine (g3d_eq_zero L hsq hskew hδ0 hδ X N he i.1 q l _ hl).2.resolve_left ?_
    change t * β.toFun i.1 q ≠ 0
    rw [hβ1 i.1 q (hz0 _), mul_one]
    exact ht
  obtain ⟨U₀, U', M, hU, hM⟩ := g2fFam_rd L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF
    hδ0 hδ X.hc0 X.hc1 X.hsl i.1 q hqSM
  have hpt := fun x (hx : s₀ x ∈ U₀) => g3d_read_pt hM hg hx (hz0 x) (hu x) (hdom x)
  have hs : q ∈ ((CH) i.1).P.smoothSet := by
    obtain ⟨-, θ, hθ, -⟩ := hpt _ hU
    exact (M.mem_smoothSet_iff hU).2
      ((LocalBundle.mem_smoothSet_iff _ (u0x)).2 (g3d_const_smooth (RKx) hθ))
  have hys : g3cMk (HH) i q ∈ (MM).X.PObj.smoothSet :=
    ((g2fSg (HH) i).mem_smoothSet_iff (mem_univ q)).1 hs
  have hsec := G2fRd.sec hM hg
  have hJ : ∀ x, J₀ (J₀ x) = -x := fun x => congrFun (congrArg DFunLike.coe hsq) x
  obtain ⟨o', ho', hor⟩ := g3d_cx_read _ _ (hoo.at i hqSM ⟨_, hu _⟩) hJ hs hM hsec hU
  have hβ2 := hβ.eventually_one hsol
  obtain ⟨V₁, hV₁, hVo, hqV₁⟩ := eventually_nhds_iff.1 hβ2
  obtain ⟨V, s, hV, hqV, hss, hπ⟩ := ((BR).smul (β.scale t)).smooth i.1 q
  have hrep := isLocalRepOn_g3cLam (HH) ((BR).smul (β.scale t)) (by norm_num : 0 < 24) i hV hss hπ
  obtain ⟨W, hWo, hyW, hΘ⟩ := G3eSec.weight (SHS)
    (Θ := fun y => (g3cLam (HH) ((BR).smul (β.scale t)) (FF y) : ℚ)) (fun y => NNRat.cast_nonneg _)
    (q := 2 / 24) (fun x => by rw [hwt _ ⟨x, rfl⟩]; norm_num)
    (fun y h => (hpos y).1 (NNRat.cast_pos.1 h)) (torusPi L e)
  have hbr : ∃ l, N.br (g2fsh (M.ϕ q)) l = 0 := (N.br_zero _).2 (hpt _ hU).1
  have hval : ∀ j, ∀ q' ∈ U₀ ∩ (V ∩ V₁), ∃ l, ∀ τ, g2b_HX (g2aCst J₀ hsq) X.S X.j (h0 := hδ0.le)
      (hmono := hmono) X.F X.hS X.hF isCutoff_stdCutoff X.hc0 X.hc1 (M.Φ (s j q')).2 τ =
      (t * N.kap (g2fsh (M.ϕ q')) τ) • g2d_mul J₀ (conj (N.br (g2fsh (M.ϕ q')) l)) e₀ := by
    intro j q' hq'
    obtain ⟨σ, h3⟩ := hπ q' hq'.2.1
    obtain ⟨l, hl⟩ := g3d_read_val hM N e₀ hq'.1 (v := (BR).val i.1 q' (σ j)) (fun τ u =>
      let ⟨σ', h4⟩ := g3Br_read L hsq hskew hδ0 hδ X N e₀ i.1 q' u; ⟨_, h4 (σ j)⟩)
    refine ⟨l, fun τ => ?_⟩
    have h5 : (β.scale t).toFun i.1 q' = t := by
      change t * β.toFun i.1 q' = t
      rw [hV₁ q' hq'.2.2, mul_one]
    rw [h3 j, G3Br.smul_val, h5, g3d_read_smul M hq'.1, map_smul, Pi.smul_apply, hl, smul_smul]
  have key := g3d_frWt_sigma (HH) (SS) k' δ' (FR) (BU) (RKx) (RXx) hJ (u0x) hT hs hyp hWo
    (hy ▸ hyW) (Zs := range (SH)) ⟨_, hy⟩ hΘ hV hqV hrep
    (F0x).toIsScFredholmSection (BMx).hasScPlusSectionsThrough M
    hsec hU ho' hor N he ht hVo hqV₁ hval hbr hE (SHS) hflat hs₀ (e := e) rfl
    (fun O hO heO hOU => g3d_sheet_loc (RKx) L hO heO
      (M.base.isScSmoothOn.continuousOn.comp (hflat.comp (torus_continuous_pi L)).continuousOn
        fun z hz => hOU hz)
      (fun z hz => (hpt _ (hOU hz)).1) fun z hz => (hpt _ (hOU hz)).2) b hb
  rw [hy]
  refine key.trans ?_
  rw [hwt _ hyS]
  norm_num

end Aux

end GWMemoir
