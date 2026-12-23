import GWMemoir.G1YE4
import GWMemoir.G1YD2

/-!
# The torus charts: uniformizers `{(τ, [w]) : τ ∈ D}` with the stabilizer of `τ₀`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.9 and 3.11
(pp. 67–68), Proposition 3.12 and Theorem 3.13, for the smooth tori with one marked point and maps
into `Q = E / Λ`.

`G1ydTO = {Re τ > 0} × K_c / Λ` (`GWMemoir.G1YD2`) is the M-polyfold of the torus chart, with the
action `A (τ, [w]) = (A τ, [w ∘ A⁻¹])` of `SL₂(ℤ)`; `K_c`, `c ≠ 0` fixed, is identified with
`H³(S¹ × S¹, E)` by `⊕_c`.

* `g1ye_sh`: the shape `(τ, [w]) ↦ τ`; `g1ye_act`: the action; `g1ye_fO`: the map `⊕_c η_w`.
* **`g1ye_torFam`**: the torus chart as a family `G1yeFam L`, `Ψ(τ, [w]) = (T_τ, 0, π_Λ ∘ ⊕_c η_w)`
  (`g1ye_torFam_Psi`).
* `g1ye_torFam_iso`: every stable map with null-homotopic map whose domain is isomorphic to `T_τ`
  is isomorphic to some `Ψ(τ, [w])`.
* **`g1ye_torUnif`**: the uniformizer over a slice `D` at `τ₀`; **`g1ye_torUnif_loc`**,
  `g1ye_torUnif_lamCont`, `g1ye_torUnif_lamSep`, `g1ye_torUnif_secondCountable`: transitions
  between two of them, the multiplier, second countability.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-! ## 1. The two forms of the action on the shapes -/

lemma g1ye_den_eq (A : SL2) (t : ℂ) : g1ya_den A t = g1yb_den A t := by
  rw [g1ya_den, g1yb_den]
  ring

lemma g1ye_mob_eq (A : SL2) (τ : G1ybSh) : g1ya_mob A τ.1 = (A • τ).1 := by
  rw [g1yb_act_val, g1ya_mob, g1yb_actC, g1ye_den_eq]

/-! ## 2. The representatives and the shapes -/

section Tor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "GG" => g1ya_G hD β hc0 (gwIsoKP_a1_half hF hc1)
local notation "PI" => gwIsoLS_proj S j hβ hF hD c
local notation "OT" => g1ya_torO S j hD hF hδ0 hβ hc1
local notation "KT" => ScSplicing.core (g1ya_torSplicing S j hD hF hδ0 hβ hc1)
local notation "TA" => g1ya_torAct S j hD hS hF hδ0 hβ hc0 hc1

local notation "CST" => g1yd_cst hD
local notation "QT" => G1ydTO L S j hD hF hδ0 hβ hc1
local notation "PP" => g1ydTP L S j hD hF hδ0 hβ hc1

/-- `[τ, w] = [τ', w']` exactly when `τ = τ'` and `w' = w + λ`, `λ ∈ Λ`. -/
theorem g1ye_P_eq_iff (q q' : OT) : PP q = PP q' ↔
    q.down.1.1 = q'.down.1.1 ∧ ∃ l ∈ L.Λ, q'.down.1.2 = q.down.1.2 + CST l :=
  g1ydTP_eq_iff L S j hD hF hδ0 hβ hc1 q q'

/-- A chosen representative of a class. -/
def g1ye_rep (z : QT) : OT := (g1ydTP_surjective L S j hD hF hδ0 hβ hc1 z).choose

local notation "RR" => g1ye_rep L S j hD hF hδ0 hβ hc1

theorem g1ye_P_rep (z : QT) : PP (RR z) = z :=
  (g1ydTP_surjective L S j hD hF hδ0 hβ hc1 z).choose_spec

/-- The shape of a point of the torus chart. -/
def g1ye_shO (q : OT) : G1ybSh :=
  ⟨q.down.1.1, ((g1ya_tor_mem_iff S j hD hF hδ0 hβ hc1 _ _).1 q.down.2).1⟩

local notation "SO" => g1ye_shO S j hD hF hδ0 hβ hc1

/-- The point `(τ, w)` of the torus chart. -/
def g1ye_pt (τ : G1ybSh) (w : SE 0) (hw : PI w = w) : OT :=
  ULift.up ⟨(τ.1, w), (g1ya_tor_mem_iff S j hD hF hδ0 hβ hc1 _ _).2 ⟨τ.2, hw⟩⟩

theorem g1ye_shO_pt (τ : G1ybSh) (w : SE 0) (hw : PI w = w) :
    SO (g1ye_pt S j hD hF hδ0 hβ hc1 τ w hw) = τ := rfl

theorem g1ye_shO_continuous : Continuous SO :=
  continuous_induced_rng.2
    (continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown))

/-- **The shape `[τ, w] ↦ τ`.** -/
def g1ye_sh (z : QT) : G1ybSh := SO (RR z)

local notation "SH" => g1ye_sh L S j hD hF hδ0 hβ hc1

theorem g1ye_sh_mk (q : OT) : SH (PP q) = SO q :=
  G1ybSh.ext ((g1ye_P_eq_iff L S j hD hF hδ0 hβ hc1 _ _).1
    (g1ye_P_rep L S j hD hF hδ0 hβ hc1 (PP q))).1

theorem g1ye_sh_continuous : Continuous SH := by
  have hp := g1ydTP_isLocalScDiffeo L S j hD hF hδ0 hβ hc1
  refine (hp.isLocalHomeomorph.isOpenMap.isQuotientMap hp.isLocalHomeomorph.continuous
    (g1ydTP_surjective L S j hD hF hδ0 hβ hc1)).continuous_iff.2 ?_
  have e : SH ∘ PP = SO := funext fun q => g1ye_sh_mk L S j hD hF hδ0 hβ hc1 q
  rw [e]
  exact g1ye_shO_continuous S j hD hF hδ0 hβ hc1

/-! ## 3. The action of `SL₂(ℤ)` -/

theorem g1ye_shO_act (M : SL2) (q : OT) : SO (TA M q) = M • SO q :=
  G1ybSh.ext (g1ye_mob_eq M (SO q))

/-- **The action `A [τ, w] = [A τ, w ∘ A⁻¹]` of `SL₂(ℤ)`.** -/
def g1ye_act (M : SL2) (z : QT) : QT :=
  letI := g1ydTAct L S j hD hS hF hδ0 hβ hc0 hc1
  M • z

local notation "AQ" => g1ye_act L S j hD hS hF hδ0 hβ hc0 hc1

theorem g1ye_act_mk (M : SL2) (q : OT) : AQ M (PP q) = PP (TA M q) :=
  g1ydTAct_mk L S j hD hS hF hδ0 hβ hc0 hc1 M q

/-- **`SL₂(ℤ)` acts by sc-smooth maps.** -/
theorem g1ye_act_smooth (M : SL2) : (g1ydTPoly L S j hD hF hδ0 hβ hc1).IsScSmoothMap
    (g1ydTPoly L S j hD hF hδ0 hβ hc1) (AQ M) := g1ydTAct_smooth L S j hD hS hF hδ0 hβ hc0 hc1 M

theorem g1ye_act_one (z : QT) : AQ 1 z = z :=
  letI := g1ydTAct L S j hD hS hF hδ0 hβ hc0 hc1
  one_smul SL2 z

theorem g1ye_act_mul (M N : SL2) (z : QT) : AQ (M * N) z = AQ M (AQ N z) :=
  letI := g1ydTAct L S j hD hS hF hδ0 hβ hc0 hc1
  mul_smul M N z

theorem g1ye_sh_act (M : SL2) (z : QT) : SH (AQ M z) = M • SH z := by
  obtain ⟨q, rfl⟩ := g1ydTP_surjective L S j hD hF hδ0 hβ hc1 z
  refine (congrArg SH (g1ye_act_mk L S j hD hS hF hδ0 hβ hc0 hc1 M q)).trans ?_
  refine (g1ye_sh_mk L S j hD hF hδ0 hβ hc1 _).trans
    ((g1ye_shO_act S j hD hS hF hδ0 hβ hc0 hc1 M q).trans ?_)
  exact congrArg (M • ·) (g1ye_sh_mk L S j hD hF hδ0 hβ hc1 q).symm

/-! ## 4. The stable maps `Ψ[τ, w]` -/

/-- The map `⊕_c η_w` of a point `(τ, w)`. -/
def g1ye_fO (q : OT) : G1yaT → E := GG q.down.1.2

local notation "FO" => g1ye_fO S j hD hF hδ0 hβ hc0 hc1

include hS in
theorem g1ye_fO_mem (q : OT) : FO q ∈ g1ya_Hk E 3 := g1ya_G_mem hD hS hF hβ hc0 hc1 _

include hS in
theorem g1ye_fO_continuous (q : OT) : Continuous (FO q) :=
  g1ya_Hk_continuous (g1ye_fO_mem S j hD hS hF hδ0 hβ hc0 hc1 q)

include S hS hδ0 in
/-- `⊕_c η_{w'} = ⊕_c η_w + l` exactly when `w' = w + l`, for `w, w' ∈ K_c`. -/
theorem g1ye_G_add_iff {w w' : SE 0} (hw : PI w = w) (hw' : PI w' = w') (l : E) :
    (∀ t, GG w' t = GG w t + l) ↔ w' = w + CST l := by
  constructor
  · intro h
    refine g1ya_G_inj S j hD hS hF hδ0 hβ hc0 hc1 hw' ?_ (funext fun t => ?_)
    · rw [map_add, g1yd_proj_cst S j hD hF hδ0 hβ hc1, hw]
    · exact (h t).trans (g1yd_G_add_cst hD hc0 _ w l t).symm
  · rintro rfl t
    exact g1yd_G_add_cst hD hc0 _ w l t

theorem g1ye_mem_K (q : OT) : PI q.down.1.2 = q.down.1.2 :=
  ((g1ya_tor_mem_iff S j hD hF hδ0 hβ hc1 _ _).1 q.down.2).2

/-- `Φ(M, z)` on the level of the lifts. -/
theorem g1ye_mor_comm (M : SL2) (z : QT) (x : G1yaT) :
    torusPi L (FO (RR (AQ M z)) (g1yb_sl M x)) = torusPi L (FO (RR z) x) := by
  have h : PP (TA M (RR z)) = PP (RR (AQ M z)) := by
    refine (g1ye_act_mk L S j hD hS hF hδ0 hβ hc0 hc1 M _).symm.trans ?_
    rw [g1ye_P_rep, g1ye_P_rep]
  obtain ⟨-, l, hl, h2⟩ := (g1ye_P_eq_iff L S j hD hF hδ0 hβ hc1 _ _).1 h
  have e1 : FO (RR (AQ M z)) (g1yb_sl M x) = FO (RR z) x + l := by
    change GG (RR (AQ M z)).down.1.2 _ = GG (RR z).down.1.2 x + l
    rw [h2, g1yd_G_add_cst]
    change GG (g1ya_slOp S j hD hS hF hδ0 hβ hc0 hc1 M 0 (RR z).down.1.2) (g1ya_sl M x) + l = _
    rw [g1ya_slOp_G]
    change GG (RR z).down.1.2 (g1ya_sl M⁻¹ (g1ya_sl M x)) + l = _
    rw [← g1ya_sl_mul, inv_mul_cancel, g1ya_sl_one]
  rw [e1, g1ye_pi_add L hl]

/-! ## 5. The family -/

/-- **The torus chart as a family of maps of tori**: `sh(τ, [w]) = τ`, `F(τ, [w]) = ⊕_c η_w` for
the chosen representative `w`. -/
def g1ye_torFam : G1yeFam L where
  Z := QT
  P := g1ydTPoly L S j hD hF hδ0 hβ hc1
  act := g1ydTAct L S j hD hS hF hδ0 hβ hc0 hc1
  smooth := g1ydTAct_smooth L S j hD hS hF hδ0 hβ hc0 hc1
  sh := SH
  sh_cont := g1ye_sh_continuous L S j hD hF hδ0 hβ hc1
  sh_smul := g1ye_sh_act L S j hD hS hF hδ0 hβ hc0 hc1
  F z := FO (RR z)
  F_mem z := g1ye_fO_mem S j hD hS hF hδ0 hβ hc0 hc1 _
  F_smul := g1ye_mor_comm L S j hD hS hF hδ0 hβ hc0 hc1
  sep z z' hs h := by
    obtain ⟨l, hl, h1⟩ := g1ye_lift_eq L (g1ye_fO_continuous S j hD hS hF hδ0 hβ hc0 hc1 (RR z))
      (g1ye_fO_continuous S j hD hS hF hδ0 hβ hc0 hc1 (RR z')) h
    rw [← g1ye_P_rep L S j hD hF hδ0 hβ hc1 z, ← g1ye_P_rep L S j hD hF hδ0 hβ hc1 z']
    exact (g1ye_P_eq_iff L S j hD hF hδ0 hβ hc1 _ _).2 ⟨congrArg G1ybSh.val hs, l, hl,
      (g1ye_G_add_iff S j hD hS hF hδ0 hβ hc0 hc1 (g1ye_mem_K S j hD hF hδ0 hβ hc1 _)
        (g1ye_mem_K S j hD hF hδ0 hβ hc1 _) l).1 h1⟩

local notation "TF" => g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1

/-- **`Ψ(τ, [w]) = (T_τ, 0, π_Λ ∘ ⊕_c η_w)`** for every representative `w`. -/
theorem g1ye_torFam_Psi (q : OT) : (TF).Psi hsq hskew (δ 0) (PP q) =
    g1ye_map L hsq hskew (δ 0) (SO q) (FO q) (g1ye_fO_mem S j hD hS hF hδ0 hβ hc0 hc1 q) := by
  refine (g1ye_map_eq_iff _ _).2 ⟨g1ye_sh_mk L S j hD hF hδ0 hβ hc1 q, ?_⟩
  obtain ⟨-, l, hl, h⟩ := (g1ye_P_eq_iff L S j hD hF hδ0 hβ hc1 _ _).1
    (g1ye_P_rep L S j hD hF hδ0 hβ hc1 (PP q))
  exact ⟨l, hl, (g1ye_G_add_iff S j hD hS hF hδ0 hβ hc0 hc1 (g1ye_mem_K S j hD hF hδ0 hβ hc1 _)
    (g1ye_mem_K S j hD hF hδ0 hβ hc1 _) l).2 h⟩

/-- **Every stable map of class `(3, δ₀)` with null-homotopic map and domain isomorphic to `T_τ`
is isomorphic to some `Ψ(τ, [w])`.** -/
theorem g1ye_torFam_iso {α : StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0)} {τ : G1ybSh}
    (φ : α.dom.Iso (g1yb_surf τ))
    (h : (⟨α.u, α.continuous⟩ : C(α.dom.S, TorusQ L)).Nullhomotopic) :
    ∃ z : QT, SH z = τ ∧ Nonempty (StableMap.Iso α ((TF).Psi hsq hskew (δ 0) z)) := by
  obtain ⟨f', hf', ⟨g⟩⟩ := g1ye_exists_iso_of_nullhomotopic φ h
  obtain ⟨w, hw, rfl⟩ := g1ya_G_exists S j hD hS hF hδ0 hβ hc0 hc1 hf'
  refine ⟨PP (g1ye_pt S j hD hF hδ0 hβ hc1 τ w hw), g1ye_sh_mk L S j hD hF hδ0 hβ hc1 _, ?_⟩
  rw [g1ye_torFam_Psi]
  exact ⟨g⟩

/-- The points over a nonempty set of shapes are not empty. -/
theorem g1ye_torFam_nonempty {D : Set G1ybSh} (hD' : D.Nonempty) : Nonempty ((TF).OD D) := by
  obtain ⟨τ, hτ⟩ := hD'
  refine ⟨⟨PP (g1ye_pt S j hD hF hδ0 hβ hc1 τ 0 (map_zero _)), ?_⟩⟩
  change SH _ ∈ D
  rw [g1ye_sh_mk]
  exact hτ

/-! ## 6. The uniformizers -/

section Unif

variable {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0))}
  (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β))
  {τ₀ τ₁ : G1ybSh} {D D₁ : Set G1ybSh} (hsl : G1ybIsSlice τ₀ D) (hsl₁ : G1ybIsSlice τ₁ D₁)

/-- **The torus chart over a slice `D` at `τ₀`**: `O = {(τ, [w]) : τ ∈ D, [w] ∈ K_c / Λ}`,
`G ⊂ SL₂(ℤ)` the stabilizer of `τ₀`, with action `(A τ, [w ∘ A⁻¹])`, and
`Ψ(τ, [w]) = (T_τ, 0, π_Λ ∘ ⊕_c η_w)`. -/
def g1ye_torUnif
    (hOb : ∀ z, (TF).sh z ∈ D → (TF).Psi hsq hskew (δ 0) z ∈ Ob) : (gwSub Ob hfin).Uniformizer :=
  haveI := g1ye_torFam_nonempty L S j hD hS hF hδ0 hβ hc0 hc1 ⟨τ₀, hsl.mem⟩
  (TF).unif hsq hskew (δ 0) hsl hfin hOb

theorem g1ye_torUnif_secondCountable
    (hOb : ∀ z, (TF).sh z ∈ D → (TF).Psi hsq hskew (δ 0) z ∈ Ob) : SecondCountableTopology
    (g1ye_torUnif L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 hfin hsl hOb).O :=
  haveI := g1ye_torFam_nonempty L S j hD hS hF hδ0 hβ hc0 hc1 ⟨τ₀, hsl.mem⟩
  (TF).unif_secondCountable hsq hskew (δ 0) hsl hfin hOb
    (g1ydT_secondCountable L S j hD hF hδ0 hβ hc1)

theorem g1ye_torUnif_lamCont
    (hOb : ∀ z, (TF).sh z ∈ D → (TF).Psi hsq hskew (δ 0) z ∈ Ob) : G1yeLamCont
    (g1ye_torUnif L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 hfin hsl hOb) :=
  haveI := g1ye_torFam_nonempty L S j hD hS hF hδ0 hβ hc0 hc1 ⟨τ₀, hsl.mem⟩
  (TF).lamCont hsq hskew (δ 0) hfin hsl hOb

theorem g1ye_torUnif_lamSep
    (hOb : ∀ z, (TF).sh z ∈ D → (TF).Psi hsq hskew (δ 0) z ∈ Ob) : G1yeLamSep
    (g1ye_torUnif L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 hfin hsl hOb) :=
  haveI := g1ye_torFam_nonempty L S j hD hS hF hδ0 hβ hc0 hc1 ⟨τ₀, hsl.mem⟩
  (TF).lamSep hsq hskew (δ 0) hfin hsl hOb

/-- **The transitions between two torus charts**: near a transition with matrix `A ∈ SL₂(ℤ)` it is
`(τ, [w]) ↦ (A τ, [w ∘ A⁻¹])`, covered by isomorphisms with multiplier `c(A, τ)`. -/
theorem g1ye_torUnif_loc
    (hOb : ∀ z, (TF).sh z ∈ D → (TF).Psi hsq hskew (δ 0) z ∈ Ob)
    (hOb₁ : ∀ z, (TF).sh z ∈ D₁ → (TF).Psi hsq hskew (δ 0) z ∈ Ob) : G1yeLoc
    (g1ye_torUnif L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 hfin hsl hOb)
    (g1ye_torUnif L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 hfin hsl₁ hOb₁) :=
  haveI := g1ye_torFam_nonempty L S j hD hS hF hδ0 hβ hc0 hc1 ⟨τ₀, hsl.mem⟩
  haveI := g1ye_torFam_nonempty L S j hD hS hF hδ0 hβ hc0 hc1 ⟨τ₁, hsl₁.mem⟩
  (TF).loc hsq hskew (δ 0) hfin hsl hsl₁ hOb hOb₁

end Unif

end Tor

end GWMemoir
