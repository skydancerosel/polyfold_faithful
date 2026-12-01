import GWMemoir.GwIsoPairCS
import GWMemoir.GwIsoPairLCat
import GWMemoir.GwIsoLenTransCS

/-!
# Core-smoothness and Theorem 3.13 for `{gwIsoLF_unif, gwIsoO_unif}`

The statements of `GWMemoir.GwIsoPairCS` for the uniformizer `Ψ` over the core at the length
(`gwIsoLF_unif`) and `Ψ' = gwIsoO_unif` (`GWMemoir.GwIsoIsoUnif`); the readings, the uniqueness
lemma `gwIsoPa_germ_unique` and `gwIsoPa_iso_R` are those of `GWMemoir.GwIsoPairCS`.

* **`gwIsoPb_CS`**, **`gwIsoPb_unique`**, **`gwIsoPb_exists_self`**,
  **`gwIsoPb_thm313_partial`**, **`gwIsoPb_FO_nonempty`**, **`gwIsoPb_witness`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 5. The torus points of the domains of `Ψ`, with the branch of the twist near `a₀` -/

section TorB

/-- **The torus points of `S_a`, `a ≠ 0`, with the branch of the twist near `a₀`**: `x` reads
as `sh_{m(a)}(Φ_a(x))`, where `m(a) = round(θ(a) - ϑ(a))`, `θ` is the branch of the twist that
is smooth near `a₀` (`gwIsoPa_theta`) and `ϑ(a)` the twist of `S_a`. Since
`sh_m ∘ κ_{(L, ϑ)} = κ_{(L, ϑ + m)}`, this is `Φ_a` with the twist `θ(a)` in place of `ϑ(a)`;
on `W` it is `Φ_{a₀} ∘ φ_a` (`gwIsoQG_Phi_isoShape`). HWZ read a point near the neck in the
discs `D_x`, `D_y` (pp. 27–28), with no branch of the twist; `θ` keeps that reading smooth in
`a` across the negative real axis, where `ϑ` jumps. -/
def gwIsoPb_IsTorPtB (a₀ : ℂ) (X : NodalSurface 1) (x : X.S) (t : GwIsoPaT) : Prop :=
  ∃ (a : ℂ) (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (h : X = gwIsoT_surf ha0' ha'),
    gwIsoPa_sh (round (gwIsoPa_theta a₀ a - glTwist a))
      (gwIsoT_Phi a (cast (congrArg NodalSurface.S h) x)) = t

/-- The shear is injective. -/
lemma gwIsoPb_sh_inj (m : ℤ) {u v : UnitAddCircle × UnitAddCircle}
    (h : gwIsoPa_sh m u = gwIsoPa_sh m v) : u = v := by
  rw [← gwIsoPa_sh_sh m u, h, gwIsoPa_sh_sh]

/-- `sh_0` is the identity. -/
lemma gwIsoPb_sh_zero (u : UnitAddCircle × UnitAddCircle) : gwIsoPa_sh 0 u = u := by
  obtain ⟨x, y⟩ := u
  simp [gwIsoPa_sh]

/-- The shear commutes with `t ↦ -t`. -/
lemma gwIsoPb_sh_neg (m : ℤ) (u : UnitAddCircle × UnitAddCircle) :
    gwIsoPa_sh m (-u) = -gwIsoPa_sh m u := by
  obtain ⟨x, y⟩ := u
  refine Prod.ext rfl ?_
  change -y - m • (-x) = -(y - m • x)
  rw [smul_neg]
  abel

/-- The shear commutes with the action of `ℤ/2` on `T`. -/
lemma gwIsoPb_sh_sgn (m : ℤ) (g : Multiplicative (ZMod 2)) (u : GwIsoPaT) :
    gwIsoPa_sh m (gwIsoPa_sgn g u) = gwIsoPa_sgn g (gwIsoPa_sh m u) := by
  by_cases h : Multiplicative.toAdd g = 0
  · simp only [gwIsoPa_sgn, if_pos h]
    exact (if_pos h).symm
  · simp only [gwIsoPa_sgn, if_neg h]
    exact (gwIsoPb_sh_neg m u).trans (if_neg h).symm

lemma gwIsoPb_IsTorPtB_val {a₀ : ℂ} {X : NodalSurface 1} {x : X.S} {t t' : GwIsoPaT}
    (h1 : gwIsoPb_IsTorPtB a₀ X x t) (h2 : gwIsoPb_IsTorPtB a₀ X x t') : t = t' := by
  obtain ⟨a, ha0', ha', hX, e⟩ := h1
  obtain ⟨b, hb0, hb, hX', e'⟩ := h2
  subst hX
  obtain rfl := gwIsoTC_surf_inj hX'
  change gwIsoPa_sh (round (gwIsoPa_theta a₀ a - glTwist a)) (gwIsoT_Phi a x) = t at e
  change gwIsoPa_sh (round (gwIsoPa_theta a₀ a - glTwist a)) (gwIsoT_Phi a x) = t' at e'
  exact e.symm.trans e'

lemma gwIsoPb_IsTorPtB_inj {a₀ : ℂ} {X : NodalSurface 1} {x x' : X.S} {t : GwIsoPaT}
    (h1 : gwIsoPb_IsTorPtB a₀ X x t) (h2 : gwIsoPb_IsTorPtB a₀ X x' t) : x = x' := by
  obtain ⟨a, ha0', ha', hX, e⟩ := h1
  obtain ⟨b, hb0, hb, hX', e'⟩ := h2
  subst hX
  obtain rfl := gwIsoTC_surf_inj hX'
  change gwIsoPa_sh (round (gwIsoPa_theta a₀ a - glTwist a)) (gwIsoT_Phi a x) = t at e
  change gwIsoPa_sh (round (gwIsoPa_theta a₀ a - glTwist a)) (gwIsoT_Phi a x') = t at e'
  exact (gwIsoT_Phi_bijective ha0' ha').1 (gwIsoPb_sh_inj _ (e.trans e'.symm))

lemma gwIsoPb_IsTorPtB_of_eq (a₀ : ℂ) {X : NodalSurface 1} {a : ℂ} {ha0' : a ≠ 0}
    {ha' : ‖a‖ < 1 / 2} (h : X = gwIsoT_surf ha0' ha') (x : X.S) :
    gwIsoPb_IsTorPtB a₀ X x (gwIsoPa_sh (round (gwIsoPa_theta a₀ a - glTwist a))
      (gwIsoT_Phi a (cast (congrArg NodalSurface.S h) x))) :=
  ⟨a, ha0', ha', h, rfl⟩

end TorB

/-! ## 6. The readings of the four transition sets -/

section Pair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "KO" => ScSplicing.core (gwIsoIU_splicing S j hD hF hδ0 hβ ha1)
local notation "KK" => ScSplicing.core (gwIsoLS_splicing S j hβ hF hD hδ0)
local notation "PF" => gwIsoLF_Psi om S j hD hS hF hδ0 hδ hβ
local notation "PO" => gwIsoIU_Psi om S j hD hS hF hδ0 hβ ha0 ha1
local notation "MGF" => gwIsoLF_morG om S j hD hS hF hδ0 hδ hβ
local notation "MGO" => gwIsoIU_morG om S j hD hS hF hδ0 hβ ha0 ha1
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "ΨF" => gwIsoPb_PsiF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨO" => gwIsoPb_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "UP" => gwIsoPb_UC om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "RT" => gwIsoPa_IsTorPt ha0 (ha)

/-- **`Ψ'(g, q)` on `T`**: a torus point `t` of `Ψ'(q)` goes to `g t` of `Ψ'(g ∗ q)`. -/
lemma gwIsoPb_morO_rel (g : Multiplicative (ZMod 2)) (q' : KO) (x : (MGO g q').1.dom.S)
    (t : GwIsoPaT) (h : RT (MGO g q').1.dom x t) :
    RT (MGO g q').2.1.dom ((MGO g q').2.2.φ.φ x) (gwIsoPa_sgn g t) := by
  have e : t = gwIsoT_Phi a₀ x :=
    gwIsoPa_IsTorPt_val ha0 (ha) h (gwIsoPa_IsTorPt_mk ha0 (ha) (gwIsoO_P a₀ q'.1.1) x)
  subst e
  have e1 := gwIsoO_dIso_apply ha0 (ha) (gwIsoO_P a₀ q'.1.1) g x
  refine ⟨gwIsoO_P a₀ q'.1.1, rfl, ?_⟩
  exact (congrArg (gwIsoT_Phi a₀) e1).trans (gwIsoPa_Phi_dIso ha0 (ha) g x)

/-- **`Ψ(g, q)` on `T`**: a torus point `t` of `Ψ(q) = (S_a, …)` goes to `g t`. -/
lemma gwIsoPb_morF_rel (g : Multiplicative (ZMod 2)) (q : KK) (x : (MGF g q).1.dom.S)
    (t : GwIsoPaT) (h : gwIsoPb_IsTorPtB a₀ (MGF g q).1.dom x t) :
    gwIsoPb_IsTorPtB a₀ (MGF g q).2.1.dom ((MGF g q).2.2.φ.φ x) (gwIsoPa_sgn g t) := by
  by_cases hq : q.1.1 = 0
  · obtain ⟨a, ha0', ha', hX, -⟩ := h
    have e : (MGF g q).1.dom = sphereNode := by
      rw [gwIsoLF_morG_src, gwIsoLF_Psi_zero om S j hD hS hF hδ0 hδ hβ hq]
      rfl
    exact (gwIsoTC_surf_ne_sphere (hX.symm.trans e)).elim
  · revert x h
    rw [gwIsoLF_morG_ne om S j hD hS hF hδ0 hδ hβ g hq]
    intro x h
    have hlt := gwIsoLG_core_lt S j hD hF hδ0 hβ q.2
    have e := gwIsoPb_IsTorPtB_val h (gwIsoPb_IsTorPtB_of_eq a₀ (ha0' := hq) (ha' := hlt) rfl x)
    subst e
    exact ⟨q.1.1, hq, hlt, rfl, (congrArg (gwIsoPa_sh _) (gwIsoPa_Phi_dIso hq hlt g x)).trans
      (gwIsoPb_sh_sgn _ g _)⟩

lemma gwIsoPb_read_morO (g : Multiplicative (ZMod 2)) (q' : KO) (t : GwIsoPaT) :
    gwIsoPa_read RT RT (MGO g q') t = gwIsoPa_sgn g t := by
  obtain ⟨x, hx⟩ := gwIsoPa_IsTorPt_exists ha0 (ha) (X := (MGO g q').1.dom)
    (P := gwIsoO_P a₀ q'.1.1) rfl t
  exact gwIsoPa_read_eq (Rs := RT) (Rt := RT) (fun _ _ _ _ => gwIsoPa_IsTorPt_inj ha0 (ha))
    (fun _ _ _ _ => gwIsoPa_IsTorPt_val ha0 (ha)) hx
    (gwIsoPb_morO_rel om S j hD hS hF hδ0 hβ ha0 ha1 g q' x t hx)

/-- The domains of an element of `M(Ψ, Ψ')`: `S_a`, `a ≠ 0`, and `(S_{a₀}, j_P)`. -/
lemma gwIsoPb_FO_dom (k : (ΨF).Trans (ΨO)) :
    ∃ (a : ℂ) (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (P : GwIsoTP),
      k.mor.1.1.dom = gwIsoT_surf ha0' ha' ∧ k.mor.1.2.1.dom = gwIsoO_surf ha0 (ha) P := by
  have f := ((gwIsoPa_trans_exists_iff k.src k.tgt).1 ⟨k, rfl, rfl⟩).some
  have hne := gwIsoPb_FO_ne om S j hD hS hF hδ0 hδ hβ ha0 ha1 k.src k.tgt f
  have hlt := gwIsoLG_core_lt S j hD hF hδ0 hβ k.src.down.2
  refine ⟨_, hne, hlt, gwIsoO_P a₀ k.tgt.down.1.1, ?_, ?_⟩
  · exact congrArg StableMap.dom ((gwIsoPa_mor_src k).trans
      (gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ hne))
  · exact congrArg StableMap.dom (gwIsoPa_mor_tgt k)

/-- The domains of an element of `M(Ψ', Ψ)`. -/
lemma gwIsoPb_OF_dom (k : (ΨO).Trans (ΨF)) :
    ∃ (a : ℂ) (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (P : GwIsoTP),
      k.mor.1.1.dom = gwIsoO_surf ha0 (ha) P ∧ k.mor.1.2.1.dom = gwIsoT_surf ha0' ha' := by
  have f := ((gwIsoPa_trans_exists_iff k.tgt k.src).1 ⟨k.inv, rfl, rfl⟩).some
  have hne := gwIsoPb_FO_ne om S j hD hS hF hδ0 hδ hβ ha0 ha1 k.tgt k.src f
  have hlt := gwIsoLG_core_lt S j hD hF hδ0 hβ k.tgt.down.2
  refine ⟨_, hne, hlt, gwIsoO_P a₀ k.src.down.1.1, ?_, ?_⟩
  · exact congrArg StableMap.dom (gwIsoPa_mor_src k)
  · exact congrArg StableMap.dom ((gwIsoPa_mor_tgt k).trans
      (gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ hne))

/-- The reading of `M(Ψ, Ψ)`: `φ(e₁)` on the core. -/
def gwIsoPb_rFF (k : (ΨF).Trans (ΨF)) : S2 := gwIsoTC_coreMap k.mor.1 (pt 1)

/-- The reading of `M(Ψ, Ψ')`: `φ(e₁)` on `T`. -/
def gwIsoPb_rFO (k : (ΨF).Trans (ΨO)) : GwIsoPaT :=
  gwIsoPa_read gwIsoTC_IsCorePt RT k.mor.1 (pt 1)

/-- The reading of `M(Ψ', Ψ')`: `φ(Φ_{a₀}⁻¹ t₀)` on `T`. -/
def gwIsoPb_rOO (k : (ΨO).Trans (ΨO)) : GwIsoPaT :=
  gwIsoPa_read RT RT k.mor.1 (gwIsoPa_t0 a₀)

/-- The reading of `M(Ψ', Ψ)`: `φ(Φ_{a₀}⁻¹ t₀)` on `T` through `sh_{m(a)} ∘ Φ_a`. -/
def gwIsoPb_rOF (k : (ΨO).Trans (ΨF)) : GwIsoPaT :=
  gwIsoPa_read RT (gwIsoPb_IsTorPtB a₀) k.mor.1 (gwIsoPa_t0 a₀)

lemma gwIsoPb_rFF_hat (g : GwIsoUG) (q : (ΨF).O) :
    gwIsoPb_rFF om S j hD hS hF hδ0 hδ hβ ha0 ha1 ((ΨF).hat (g, q)) =
      gwIso_dom g.down (pt 1) :=
  gwIsoLTC_coreMap_morG om S j hD hS hF hδ0 hδ hβ g.down q.down gwIsoTC_pt1_core

lemma gwIsoPb_rOO_hat (g : GwIsoUG) (q : (ΨO).O) :
    gwIsoPb_rOO om S j hD hS hF hδ0 hδ hβ ha0 ha1 ((ΨO).hat (g, q)) =
      gwIsoPa_sgn g.down (gwIsoPa_t0 a₀) :=
  gwIsoPb_read_morO om S j hD hS hF hδ0 hβ ha0 ha1 g.down q.down _

lemma gwIsoPb_FF_two (k k' : (ΨF).Trans (ΨF)) (h : k'.src = k.src) :
    k' = k ∨ gwIsoPb_rFF om S j hD hS hF hδ0 hδ hβ ha0 ha1 k' =
      gwIso_R (gwIsoPb_rFF om S j hD hS hF hδ0 hδ hβ ha0 ha1 k) := by
  obtain ⟨g, hg⟩ := gwIsoPa_trans_eq_hat k
  obtain ⟨g', hg'⟩ := gwIsoPa_trans_eq_hat k'
  rw [h] at hg'
  rcases gwIsoTC_dom_eq_or g' g with rfl | e
  · exact Or.inl (hg'.trans hg.symm)
  · right
    rw [(congrArg (gwIsoPb_rFF om S j hD hS hF hδ0 hδ hβ ha0 ha1) hg).trans
        (gwIsoPb_rFF_hat om S j hD hS hF hδ0 hδ hβ ha0 ha1 g k.src),
      (congrArg (gwIsoPb_rFF om S j hD hS hF hδ0 hδ hβ ha0 ha1) hg').trans
        (gwIsoPb_rFF_hat om S j hD hS hF hδ0 hδ hβ ha0 ha1 g' k.src)]
    exact e

lemma gwIsoPb_FF_ne (k : (ΨF).Trans (ΨF)) :
    gwIso_R (gwIsoPb_rFF om S j hD hS hF hδ0 hδ hβ ha0 ha1 k) ≠
      gwIsoPb_rFF om S j hD hS hF hδ0 hδ hβ ha0 ha1 k := by
  obtain ⟨g, hg⟩ := gwIsoPa_trans_eq_hat k
  rw [(congrArg (gwIsoPb_rFF om S j hD hS hF hδ0 hδ hβ ha0 ha1) hg).trans
    (gwIsoPb_rFF_hat om S j hD hS hF hδ0 hδ hβ ha0 ha1 g k.src)]
  exact gwIsoTC_R_dom_ne g

lemma gwIsoPb_OO_two (k k' : (ΨO).Trans (ΨO)) (h : k'.src = k.src) :
    k' = k ∨ gwIsoPb_rOO om S j hD hS hF hδ0 hδ hβ ha0 ha1 k' =
      -gwIsoPb_rOO om S j hD hS hF hδ0 hδ hβ ha0 ha1 k := by
  obtain ⟨g, hg⟩ := gwIsoPa_trans_eq_hat k
  obtain ⟨g', hg'⟩ := gwIsoPa_trans_eq_hat k'
  rw [h] at hg'
  rcases gwIsoPa_sgn_two g g' (gwIsoPa_t0 a₀) with rfl | e
  · exact Or.inl (hg'.trans hg.symm)
  · right
    rw [(congrArg (gwIsoPb_rOO om S j hD hS hF hδ0 hδ hβ ha0 ha1) hg).trans
        (gwIsoPb_rOO_hat om S j hD hS hF hδ0 hδ hβ ha0 ha1 g k.src),
      (congrArg (gwIsoPb_rOO om S j hD hS hF hδ0 hδ hβ ha0 ha1) hg').trans
        (gwIsoPb_rOO_hat om S j hD hS hF hδ0 hδ hβ ha0 ha1 g' k.src)]
    exact e

lemma gwIsoPb_OO_ne (k : (ΨO).Trans (ΨO)) :
    -gwIsoPb_rOO om S j hD hS hF hδ0 hδ hβ ha0 ha1 k ≠
      gwIsoPb_rOO om S j hD hS hF hδ0 hδ hβ ha0 ha1 k := by
  obtain ⟨g, hg⟩ := gwIsoPa_trans_eq_hat k
  rw [(congrArg (gwIsoPb_rOO om S j hD hS hF hδ0 hδ hβ ha0 ha1) hg).trans
    (gwIsoPb_rOO_hat om S j hD hS hF hδ0 hδ hβ ha0 ha1 g k.src)]
  exact gwIsoPa_sgn_ne (gwIsoPa_t0_ne ha0 (ha)) g

lemma gwIsoPb_FO_val (k : (ΨF).Trans (ΨO)) :
    ∃ x, gwIsoTC_IsCorePt k.mor.1.1.dom x (pt 1) ∧
      RT k.mor.1.2.1.dom (k.mor.1.2.2.φ.φ x) (gwIsoPb_rFO om S j hD hS hF hδ0 hδ hβ ha0 ha1 k) := by
  obtain ⟨a, ha0', ha', P, hX, hY⟩ := gwIsoPb_FO_dom om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
  obtain ⟨x, hx⟩ := gwIsoPa_IsCorePt_exists hX gwIsoTC_pt1_core
  have hy := gwIsoPa_IsTorPt_of_eq ha0 (ha) hY (k.mor.1.2.2.φ.φ x)
  have e := gwIsoPa_read_eq (Rs := gwIsoTC_IsCorePt) (Rt := RT)
    (fun _ _ _ _ => gwIsoTC_IsCorePt_inj) (fun _ _ _ _ => gwIsoPa_IsTorPt_val ha0 (ha)) hx hy
  refine ⟨x, hx, ?_⟩
  change RT _ _ (gwIsoPa_read gwIsoTC_IsCorePt RT k.mor.1 (pt 1))
  rw [e]
  exact hy

lemma gwIsoPb_OF_val (k : (ΨO).Trans (ΨF)) :
    ∃ x, RT k.mor.1.1.dom x (gwIsoPa_t0 a₀) ∧ gwIsoPb_IsTorPtB a₀ k.mor.1.2.1.dom
      (k.mor.1.2.2.φ.φ x) (gwIsoPb_rOF om S j hD hS hF hδ0 hδ hβ ha0 ha1 k) := by
  obtain ⟨a, ha0', ha', P, hX, hY⟩ := gwIsoPb_OF_dom om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
  obtain ⟨x, hx⟩ := gwIsoPa_IsTorPt_exists ha0 (ha) hX (gwIsoPa_t0 a₀)
  have hy := gwIsoPb_IsTorPtB_of_eq a₀ hY (k.mor.1.2.2.φ.φ x)
  have e := gwIsoPa_read_eq (Rs := RT) (Rt := gwIsoPb_IsTorPtB a₀)
    (fun _ _ _ _ => gwIsoPa_IsTorPt_inj ha0 (ha)) (fun _ _ _ _ => gwIsoPb_IsTorPtB_val) hx hy
  refine ⟨x, hx, ?_⟩
  change gwIsoPb_IsTorPtB a₀ _ _
    (gwIsoPa_read RT (gwIsoPb_IsTorPtB a₀) k.mor.1 (gwIsoPa_t0 a₀))
  rw [e]
  exact hy

lemma gwIsoPb_FO_tr (k : (ΨF).Trans (ΨO)) :
    gwIsoPb_rFO om S j hD hS hF hδ0 hδ hβ ha0 ha1 (transl gwIsoTS_σ k) =
      -gwIsoPb_rFO om S j hD hS hF hδ0 hδ hβ ha0 ha1 k := by
  obtain ⟨x, hx, hy⟩ := gwIsoPb_FO_val om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
  have t1 := gwIsoPa_transl_src (Ψ' := (ΨO)) gwIsoTS_σ k
  have h3 : ∀ x', RT (((ΨO).mor (gwIsoTS_σ, k.tgt)).1).1.dom x'
      (gwIsoPb_rFO om S j hD hS hF hδ0 hδ hβ ha0 ha1 k) →
      RT (((ΨO).mor (gwIsoTS_σ, k.tgt)).1).2.1.dom
        ((((ΨO).mor (gwIsoTS_σ, k.tgt)).1).2.2.φ.φ x')
        (-gwIsoPb_rFO om S j hD hS hF hδ0 hδ hβ ha0 ha1 k) := by
    intro x' hx'
    have h4 := gwIsoPb_morO_rel om S j hD hS hF hδ0 hβ ha0 ha1 gwIsoTS_σ.down k.tgt.down x' _
      hx'
    rw [gwIsoPa_sgn_sigma] at h4
    exact h4
  obtain ⟨x2, h1, h2⟩ := gwIsoPa_comp_rel (Rs := gwIsoTC_IsCorePt) (Rt := RT) t1 hx hy h3
  have e2 := gwIsoPa_read_eq (Rs := gwIsoTC_IsCorePt) (Rt := RT)
    (fun _ _ _ _ => gwIsoTC_IsCorePt_inj) (fun _ _ _ _ => gwIsoPa_IsTorPt_val ha0 (ha)) h1 h2
  have e3 := gwIsoPa_transl_mor (Ψ' := (ΨO)) gwIsoTS_σ k
  have e4 := congrArg (fun φ => gwIsoPa_read gwIsoTC_IsCorePt RT φ (pt 1)) e3
  exact e4.trans e2

lemma gwIsoPb_OF_tr (k : (ΨO).Trans (ΨF)) :
    gwIsoPb_rOF om S j hD hS hF hδ0 hδ hβ ha0 ha1 (transl gwIsoTS_σ k) =
      -gwIsoPb_rOF om S j hD hS hF hδ0 hδ hβ ha0 ha1 k := by
  obtain ⟨x, hx, hy⟩ := gwIsoPb_OF_val om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
  have t1 := gwIsoPa_transl_src (Ψ' := (ΨF)) gwIsoTS_σ k
  have h3 : ∀ x', gwIsoPb_IsTorPtB a₀ (((ΨF).mor (gwIsoTS_σ, k.tgt)).1).1.dom x'
      (gwIsoPb_rOF om S j hD hS hF hδ0 hδ hβ ha0 ha1 k) →
      gwIsoPb_IsTorPtB a₀ (((ΨF).mor (gwIsoTS_σ, k.tgt)).1).2.1.dom
        ((((ΨF).mor (gwIsoTS_σ, k.tgt)).1).2.2.φ.φ x')
        (-gwIsoPb_rOF om S j hD hS hF hδ0 hδ hβ ha0 ha1 k) := by
    intro x' hx'
    have h4 := gwIsoPb_morF_rel om S j hD hS hF hδ0 hδ hβ gwIsoTS_σ.down k.tgt.down x' _
      hx'
    rw [gwIsoPa_sgn_sigma] at h4
    exact h4
  obtain ⟨x2, h1, h2⟩ :=
    gwIsoPa_comp_rel (Rs := RT) (Rt := gwIsoPb_IsTorPtB a₀) t1 hx hy h3
  have e2 := gwIsoPa_read_eq (Rs := RT) (Rt := gwIsoPb_IsTorPtB a₀)
    (fun _ _ _ _ => gwIsoPa_IsTorPt_inj ha0 (ha)) (fun _ _ _ _ => gwIsoPb_IsTorPtB_val) h1 h2
  have e3 := gwIsoPa_transl_mor (Ψ' := (ΨF)) gwIsoTS_σ k
  have e4 := congrArg (fun φ => gwIsoPa_read RT (gwIsoPb_IsTorPtB a₀) φ (gwIsoPa_t0 a₀)) e3
  exact e4.trans e2

lemma gwIsoPb_FO_ne_gen {X Y : NodalSurface 1} (φ : X.Iso Y) {a : ℂ} {ha0' : a ≠ 0}
    {ha' : ‖a‖ < 1 / 2} (hX : X = gwIsoT_surf ha0' ha') {P : GwIsoTP}
    (hY : Y = gwIsoO_surf ha0 (ha) P) {x : X.S} {t : GwIsoPaT}
    (hx : gwIsoTC_IsCorePt X x (pt 1)) (hy : RT Y (φ.φ x) t) : -t ≠ t := by
  subst hX hY
  obtain ⟨hz, ex⟩ := gwIsoPa_IsCorePt_surf hx
  subst ex
  have e := gwIsoPa_IsTorPt_val ha0 (ha) hy (gwIsoPa_IsTorPt_mk ha0 (ha) P _)
  subst e
  intro h
  have h1 : gwIsoT_Rsa a₀ (φ.φ _) = φ.φ _ :=
    (gwIsoT_Phi_bijective ha0 (ha)).1 ((gwIsoT_Phi_Rsa ha0 (ha) _).trans h)
  have h2 := φ.φ.injective ((gwIsoPa_iso_R ha0 (ha) ha0' ha' φ _).trans h1)
  exact gwIsoPa_R_pt1 h2

lemma gwIsoPb_OF_ne_gen {X Y : NodalSurface 1} (φ : X.Iso Y) {P : GwIsoTP}
    (hX : X = gwIsoO_surf ha0 (ha) P) {a : ℂ} {ha0' : a ≠ 0} {ha' : ‖a‖ < 1 / 2}
    (hY : Y = gwIsoT_surf ha0' ha') {x : X.S} {t : GwIsoPaT}
    (hx : RT X x (gwIsoPa_t0 a₀)) (hy : gwIsoPb_IsTorPtB a₀ Y (φ.φ x) t) : -t ≠ t := by
  subst hX hY
  have ex : x = Sum.inl ⟨pt 1, gwIsoTC_pt1_core⟩ :=
    gwIsoPa_IsTorPt_inj ha0 (ha) hx (gwIsoPa_IsTorPt_mk ha0 (ha) P _)
  subst ex
  have ey := gwIsoPb_IsTorPtB_val hy
    (gwIsoPb_IsTorPtB_of_eq a₀ (ha0' := ha0') (ha' := ha') rfl _)
  subst ey
  intro h'
  have h := gwIsoPb_sh_inj _ ((gwIsoPb_sh_neg _ _).trans h')
  have h1 : gwIsoT_Rsa a (φ.φ _) = φ.φ _ :=
    (gwIsoT_Phi_bijective ha0' ha').1 ((gwIsoT_Phi_Rsa ha0' ha' _).trans h)
  set x : gwIsoT_Sa a₀ := Sum.inl ⟨pt 1, gwIsoTC_pt1_core⟩
  have h2 := gwIsoPa_iso_R ha0 (ha) ha0' ha' φ.symm (φ.φ x)
  have h5 : gwIsoT_Rsa a₀ x = x :=
    (congrArg (gwIsoT_Rsa a₀) (NodalSurface.Iso.symm_apply_apply φ x).symm).trans
      (h2.symm.trans ((congrArg φ.symm.φ h1).trans (NodalSurface.Iso.symm_apply_apply φ x)))
  exact gwIsoPa_R_pt1 h5

lemma gwIsoPb_FO_rne (k : (ΨF).Trans (ΨO)) :
    -gwIsoPb_rFO om S j hD hS hF hδ0 hδ hβ ha0 ha1 k ≠
      gwIsoPb_rFO om S j hD hS hF hδ0 hδ hβ ha0 ha1 k := by
  obtain ⟨a, ha0', ha', P, hX, hY⟩ := gwIsoPb_FO_dom om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
  obtain ⟨x, hx, hy⟩ := gwIsoPb_FO_val om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
  exact gwIsoPb_FO_ne_gen hF ha0 ha1 k.mor.1.2.2.φ hX hY hx hy

lemma gwIsoPb_OF_rne (k : (ΨO).Trans (ΨF)) :
    -gwIsoPb_rOF om S j hD hS hF hδ0 hδ hβ ha0 ha1 k ≠
      gwIsoPb_rOF om S j hD hS hF hδ0 hδ hβ ha0 ha1 k := by
  obtain ⟨a, ha0', ha', P, hX, hY⟩ := gwIsoPb_OF_dom om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
  obtain ⟨x, hx, hy⟩ := gwIsoPb_OF_val om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
  exact gwIsoPb_OF_ne_gen hF ha0 ha1 k.mor.1.2.2.φ hX hY hx hy

end Pair

/-! ## 7. Core-smoothness and Theorem 3.13 -/

section Thm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "ΨF" => gwIsoPb_PsiF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨO" => gwIsoPb_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "UP" => gwIsoPb_UC om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "RT" => gwIsoPa_IsTorPt ha0 (ha)

/-- **Core-smoothness** (memoir pp. 27–28) on `gwIsoPb_cat`: the domain isomorphisms of a germ
`q ↦ Φ(q)`, read on the core of the domains of `Ψ` and on `T` for the domains of `Ψ'`, form
an sc-smooth family `(q, x) ↦ φ_q(x)` on `V × (S² \ (D_x ∪ D_y))` (source `Ψ`) or `V × T`
(source `Ψ'`). For the pair `(Ψ', Ψ)` the targets `S_a` are read on `T` through
`sh_{m(a)} ∘ Φ_a` (`gwIsoPb_IsTorPtB`), with the branch of the twist near `a₀`. -/
def gwIsoPb_CS : CSPred (UP) := fun Ψ Ψ' Φ V =>
  (Ψ.1 = ΨF → Ψ'.1 = ΨF →
    letI := MPolyfold.paracompactSpace_prod Ψ.1.P gwIsoTC_S2Poly
    (Ψ.1.P.prod gwIsoTC_S2Poly).IsScSmoothOn gwIsoTC_S2Poly
      (fun x => gwIsoTC_coreMap (Φ x.1).mor.1 x.2) (V ×ˢ gwIsoTC_core)) ∧
  (Ψ.1 = ΨF → Ψ'.1 = ΨO →
    letI := MPolyfold.paracompactSpace_prod Ψ.1.P gwIsoTC_S2Poly
    (Ψ.1.P.prod gwIsoTC_S2Poly).IsScSmoothOn gwIsoPa_TPoly
      (fun x => gwIsoPa_read gwIsoTC_IsCorePt RT (Φ x.1).mor.1 x.2) (V ×ˢ gwIsoTC_core)) ∧
  (Ψ.1 = ΨO → Ψ'.1 = ΨO →
    letI := MPolyfold.paracompactSpace_prod Ψ.1.P gwIsoPa_TPoly
    (Ψ.1.P.prod gwIsoPa_TPoly).IsScSmoothOn gwIsoPa_TPoly
      (fun x => gwIsoPa_read RT RT (Φ x.1).mor.1 x.2) (V ×ˢ univ)) ∧
  (Ψ.1 = ΨO → Ψ'.1 = ΨF →
    letI := MPolyfold.paracompactSpace_prod Ψ.1.P gwIsoPa_TPoly
    (Ψ.1.P.prod gwIsoPa_TPoly).IsScSmoothOn gwIsoPa_TPoly
      (fun x => gwIsoPa_read RT (gwIsoPb_IsTorPtB a₀) (Φ x.1).mor.1 x.2) (V ×ˢ univ))

local notation "CSP" => gwIsoPb_CS om S j hD hS hF hδ0 hδ hβ ha0 ha1

lemma gwIsoPb_cont_slice {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X × Y → Z} {V : Set X} {s : Set Y} (hf : ContinuousOn f (V ×ˢ s))
    {y : Y} (hy : y ∈ s) : ContinuousOn (fun q => f (q, y)) V :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hq => ⟨hq, hy⟩

/-- **The germs `q ↦ Ψ̂(g, q)` are core-smooth** on every open set: on the core they read as
`(q, z) ↦ g z`. -/
theorem gwIsoPb_CS_hat_F (Ψ : (UP).Unif) (hΨ : Ψ.1 = ΨF) (g : Ψ.1.G) {V : Set Ψ.1.O}
    (hV : IsOpen V) : CSP Ψ Ψ (fun q => Ψ.1.hat (g, q)) V := by
  obtain ⟨Ψ, hm⟩ := Ψ
  change Ψ = ΨF at hΨ
  subst hΨ
  have hne := gwIsoPb_PsiF_ne_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
  refine ⟨fun _ _ => ?_, fun _ h2 => (hne h2).elim, fun h1 _ => (hne h1).elim,
    fun h1 _ => (hne h1).elim⟩
  let _ := MPolyfold.paracompactSpace_prod (ΨF).P gwIsoTC_S2Poly
  have hsm : ((ΨF).P.prod gwIsoTC_S2Poly).IsScSmoothOn gwIsoTC_S2Poly
      (gwIso_dom g.down ∘ Prod.snd) (V ×ˢ gwIsoTC_core) :=
    (MPolyfold.IsScSmoothMap.comp (gwIsoTC_dom_isScSmooth g.down)
      (MPolyfold.isScSmoothMap_snd (ΨF).P gwIsoTC_S2Poly)).mono
      (hV.prod gwIsoTC_isOpen_core) (subset_univ _)
  refine hsm.congr fun x hx => ?_
  exact (gwIsoLTC_coreMap_morG om S j hD hS hF hδ0 hδ hβ g.down x.1.down hx.2).symm

/-- **The germs `q ↦ Ψ'̂(g, q)` are core-smooth** on every open set: on `T` they read as
`(q, t) ↦ ±t`. -/
theorem gwIsoPb_CS_hat_O (Ψ : (UP).Unif) (hΨ : Ψ.1 = ΨO) (g : Ψ.1.G) {V : Set Ψ.1.O}
    (hV : IsOpen V) : CSP Ψ Ψ (fun q => Ψ.1.hat (g, q)) V := by
  obtain ⟨Ψ, hm⟩ := Ψ
  change Ψ = ΨO at hΨ
  subst hΨ
  have hne := gwIsoPb_PsiF_ne_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
  refine ⟨fun h1 _ => (hne h1.symm).elim, fun h1 _ => (hne h1.symm).elim, fun _ _ => ?_,
    fun _ h2 => (hne h2.symm).elim⟩
  let _ := MPolyfold.paracompactSpace_prod (ΨO).P gwIsoPa_TPoly
  have hsm : ((ΨO).P.prod gwIsoPa_TPoly).IsScSmoothOn gwIsoPa_TPoly
      (gwIsoPa_sgn g.down ∘ Prod.snd) (V ×ˢ univ) :=
    (MPolyfold.IsScSmoothMap.comp (gwIsoPa_sgn_isScSmooth g.down)
      (MPolyfold.isScSmoothMap_snd (ΨO).P gwIsoPa_TPoly)).mono
      (hV.prod isOpen_univ) (subset_univ _)
  refine hsm.congr fun x _ => ?_
  exact (gwIsoPb_read_morO om S j hD hS hF hδ0 hβ ha0 ha1 g.down x.1.down x.2).symm

/-- **Uniqueness in Theorem 3.13 for `{Ψ, Ψ'}`**: for every pair `(Ψ_i, Ψ_j)`, two
core-smooth transition germs through `h` agree near `s(h)`. The reading of `φ_q` at one point
(`e₁` on the core, or `t₀` on `T`) takes the values `y` and `R y ≠ y` (or `-y ≠ y`) on the two
elements over `q` and depends continuously on `q`. -/
theorem gwIsoPb_unique (Ψ Ψ' : (UP).Unif) (h : Ψ.1.Trans Ψ'.1) (V₁ : Set Ψ.1.O)
    (Φ₁ : Ψ.1.O → Ψ.1.Trans Ψ'.1) (V₂ : Set Ψ.1.O) (Φ₂ : Ψ.1.O → Ψ.1.Trans Ψ'.1)
    (h₁ : TransGerm UP CSP Ψ Ψ' h V₁ Φ₁) (h₂ : TransGerm UP CSP Ψ Ψ' h V₂ Φ₂) :
    ∃ W : Set Ψ.1.O, IsOpen W ∧ h.src ∈ W ∧ W ⊆ V₁ ∩ V₂ ∧ EqOn Φ₁ Φ₂ W := by
  obtain ⟨Ψ, α, hΨ, hα⟩ := Ψ
  obtain ⟨Ψ', α', hΨ', hα'⟩ := Ψ'
  have e₀ : Φ₁ h.src = Φ₂ h.src := h₁.2.2.1.trans h₂.2.2.1.symm
  rcases hΨ with rfl | rfl <;> rcases hΨ' with rfl | rfl
  · have c₁ := h₁.2.2.2.2.2.1 rfl rfl
    have c₂ := h₂.2.2.2.2.2.1 rfl rfl
    exact gwIsoPa_germ_unique (gwIsoPb_rFF om S j hD hS hF hδ0 hδ hβ ha0 ha1)
      gwIso_R.continuous (gwIsoPb_FF_two om S j hD hS hF hδ0 hδ hβ ha0 ha1)
      (gwIsoPb_FF_ne om S j hD hS hF hδ0 hδ hβ ha0 ha1) h₁.1 h₂.1 h₁.2.2.2.1 h₂.2.2.2.1
      (gwIsoPb_cont_slice c₁.continuousOn gwIsoTC_pt1_core)
      (gwIsoPb_cont_slice c₂.continuousOn gwIsoTC_pt1_core) h₁.2.1 h₂.2.1 e₀
  · have c₁ := h₁.2.2.2.2.2.2.1 rfl rfl
    have c₂ := h₂.2.2.2.2.2.2.1 rfl rfl
    exact gwIsoPa_germ_unique (gwIsoPb_rFO om S j hD hS hF hδ0 hδ hβ ha0 ha1)
      continuous_neg (gwIsoPa_two_of_transl gwIsoTS_G_cases _
        (gwIsoPb_FO_tr om S j hD hS hF hδ0 hδ hβ ha0 ha1))
      (gwIsoPb_FO_rne om S j hD hS hF hδ0 hδ hβ ha0 ha1) h₁.1 h₂.1 h₁.2.2.2.1 h₂.2.2.2.1
      (gwIsoPb_cont_slice c₁.continuousOn gwIsoTC_pt1_core)
      (gwIsoPb_cont_slice c₂.continuousOn gwIsoTC_pt1_core) h₁.2.1 h₂.2.1 e₀
  · have c₁ := h₁.2.2.2.2.2.2.2.2 rfl rfl
    have c₂ := h₂.2.2.2.2.2.2.2.2 rfl rfl
    exact gwIsoPa_germ_unique (gwIsoPb_rOF om S j hD hS hF hδ0 hδ hβ ha0 ha1)
      continuous_neg (gwIsoPa_two_of_transl gwIsoTS_G_cases _
        (gwIsoPb_OF_tr om S j hD hS hF hδ0 hδ hβ ha0 ha1))
      (gwIsoPb_OF_rne om S j hD hS hF hδ0 hδ hβ ha0 ha1) h₁.1 h₂.1 h₁.2.2.2.1 h₂.2.2.2.1
      (gwIsoPb_cont_slice c₁.continuousOn (mem_univ (gwIsoPa_t0 a₀)))
      (gwIsoPb_cont_slice c₂.continuousOn (mem_univ (gwIsoPa_t0 a₀))) h₁.2.1 h₂.2.1 e₀
  · have c₁ := h₁.2.2.2.2.2.2.2.1 rfl rfl
    have c₂ := h₂.2.2.2.2.2.2.2.1 rfl rfl
    exact gwIsoPa_germ_unique (gwIsoPb_rOO om S j hD hS hF hδ0 hδ hβ ha0 ha1)
      continuous_neg (gwIsoPb_OO_two om S j hD hS hF hδ0 hδ hβ ha0 ha1)
      (gwIsoPb_OO_ne om S j hD hS hF hδ0 hδ hβ ha0 ha1) h₁.1 h₂.1 h₁.2.2.2.1 h₂.2.2.2.1
      (gwIsoPb_cont_slice c₁.continuousOn (mem_univ (gwIsoPa_t0 a₀)))
      (gwIsoPb_cont_slice c₂.continuousOn (mem_univ (gwIsoPa_t0 a₀))) h₁.2.1 h₂.2.1 e₀

/-- **Existence in Theorem 3.13 for `(Ψ, Ψ)` and `(Ψ', Ψ')`**: `h = Ψ̂(g, s(h))` extends to the
core-smooth germ `q ↦ Ψ̂(g, q)` on all of `O`. -/
theorem gwIsoPb_exists_self (Ψ : (UP).Unif) (h : Ψ.1.Trans Ψ.1) :
    ∃ V Φ, TransGerm UP CSP Ψ Ψ h V Φ := by
  obtain ⟨g, hg⟩ := gwIsoPa_trans_eq_hat h
  have hs : Ψ.1.P.IsScDiffeoOn Ψ.1.P (fun y => g • y) (fun y => g⁻¹ • y) univ univ :=
    ⟨Ψ.1.smooth_smul g, Ψ.1.smooth_smul g⁻¹, mapsTo_univ _ _, mapsTo_univ _ _,
      fun y _ => inv_smul_smul g y, fun y _ => smul_inv_smul g y⟩
  refine ⟨univ, fun q => Ψ.1.hat (g, q), isOpen_univ, mem_univ _, hg.symm, fun q _ => rfl,
    ⟨fun y => g⁻¹ • y, ?_⟩, ?_⟩
  · have he : (fun q => (Ψ.1.hat (g, q)).tgt) = fun y => g • y := rfl
    rw [he, hs.image_eq]
    exact hs
  · rcases gwIsoPb_unif_cases om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ with hΨ | hΨ
    · exact gwIsoPb_CS_hat_F om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ hΨ g isOpen_univ
    · exact gwIsoPb_CS_hat_O om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ hΨ g isOpen_univ

/-- **Memoir Theorem 3.13 for `{Ψ, Ψ'}`, partial**: uniqueness of core-smooth transition germs
for all four pairs, and existence for the pairs `(Ψ, Ψ)` and `(Ψ', Ψ')`. Existence for
`(Ψ, Ψ')` and `(Ψ', Ψ)` needs the sc-smoothness of `(a, v) ↦ w(a, v)` on an open set
(`GWMemoir.GwIsoPairTrans`), which is not proved here. -/
theorem gwIsoPb_thm313_partial (Ψ Ψ' : (UP).Unif) (h : Ψ.1.Trans Ψ'.1) :
    (Ψ = Ψ' → ∃ V Φ, TransGerm UP CSP Ψ Ψ' h V Φ) ∧
      ∀ V₁ Φ₁ V₂ Φ₂, TransGerm UP CSP Ψ Ψ' h V₁ Φ₁ → TransGerm UP CSP Ψ Ψ' h V₂ Φ₂ →
        ∃ W : Set Ψ.1.O, IsOpen W ∧ h.src ∈ W ∧ W ⊆ V₁ ∩ V₂ ∧ EqOn Φ₁ Φ₂ W := by
  refine ⟨fun e => ?_, gwIsoPb_unique om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ Ψ' h⟩
  subst e
  exact gwIsoPb_exists_self om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ h

/-- **`M(Ψ, Ψ')` is not empty**: `Ψ(a₀, 0) ≅ Ψ'(0, 0)`. -/
theorem gwIsoPb_FO_nonempty : Nonempty ((ΨF).Trans (ΨO)) := by
  have hW := gwIsoPa_mem_W ha0 (ha)
  obtain ⟨hD', ht⟩ := gwIsoPb_tmap_self S j hD hS hF hδ0 hβ ha0 ha1 0 (map_zero _)
  have hiso := (gwIsoPb_trans_graph om S j hD hS hF hδ0 hβ ha0 ha1 hW 0
    (gwIsoIU_o0 S j hD hF hδ0 hβ ha1)).2 ⟨hD', Or.inl (by rw [ht]; rfl)⟩
  let q : (ΨF).O := ULift.up ⟨(a₀, 0), ha1, map_zero _⟩
  let q' : (ΨO).O := ULift.up (gwIsoIU_o0 S j hD hF hδ0 hβ ha1)
  have e : ((ΨF).obj q).1 = _ := gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := q.down) ha0
  have hiso' : Nonempty (StableMap.Iso ((ΨF).obj q).1 ((ΨO).obj q').1) := by
    rw [e]
    exact hiso
  obtain ⟨k, -, -⟩ := (gwIsoPa_trans_exists_iff q q').2 hiso'
  exact ⟨k⟩

end Thm

/-! ## 8. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Witness**: for every symplectic form and cut-off there are an atlas, an `R`-symmetry, a
neck, weights and `a₀ ≠ 0` with all hypotheses; then `gwIsoPb_thm313_partial` applies, and
`M(Ψ, Ψ')` is not empty, so the uniqueness for the mixed pairs is not vacuous. -/
theorem gwIsoPb_witness (om : SymplecticForm E E) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ)
      (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
      Nonempty ((gwIsoPb_PsiF om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ
        ha0 ha1).Trans (gwIsoPb_PsiO om S j hD hS hF nodeWeights_spec.1
          (nodeWeights_spec.2.2 0) hβ ha0 ha1)) := by
  obtain ⟨A, -, ⟨S⟩, hS, hF⟩ := gwIsoKW_exists_atlas (E := E) (fun _ => (0 : E))
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  have hD := gwIsoKD_sectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hF hS
  have ha1 := gwIsoKP_a1_pos (A := A) hF
  set a : ℂ := ((gwIsoKP_a1 A hF / 2 : ℝ) : ℂ)
  have hna : ‖a‖ = gwIsoKP_a1 A hF / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hlt : ‖a‖ < gwIsoKP_a1 A hF := by rw [hna]; linarith
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at hna; linarith
  exact ⟨A, S, j, hD, hS, hF, a, ha0, hlt, gwIsoPb_FO_nonempty om S j hD hS hF
    nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ ha0 hlt⟩

end Witness

end GWMemoir
