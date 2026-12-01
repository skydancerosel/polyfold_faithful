import GWMemoir.GwIsoPairClosed
import GWMemoir.GwIsoMixD
import GWMemoir.CokernelSphere

/-!
# The readings of the mixed transitions at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (core-smoothness,
pp. 27–28), Theorem 3.13 (pp. 69–70), for the pair `{Ψ = gwIsoLF_unif, Ψ' = gwIsoO_unif}` on
`gwIsoPb_cat` and the readings of `gwIsoPb_CS`.

Every `k ∈ M(Ψ, Ψ')` with source `(a, v)` is `g_{a₀} ∘ φ_a` (`gwIsoPb_trans_section`). On the
torus `T` the shear `φ_a` reads as `t ↦ sh_{m(a)}(t)`, `sh_m(x, y) = (x, y - m x)`, with the
integer `m(a) = θ(a) - ϑ(a)`: `θ` is the branch of the twist that is smooth near `a₀`, `ϑ` is
the twist of `S_a`, which jumps across the negative real axis.

* `gwIsoQG_m`, `gwIsoQG_m_eq`: the integer `m(a)`.
* **`gwIsoQG_mor_rel`**: for `k ∈ M(Ψ, Ψ')` there is `g ∈ ℤ/2` with `t(k) = (τ̃(a) - τ₀,
  g w(a, v))` and `Φ_{a₀}(k x) = g (sh_{m(a)} Φ_a(x))` for every point `x` of `S_a`.
* **`gwIsoQG_FO_read`**: the reading of `k ∈ M(Ψ, Ψ')` at a core point `z` is
  `g κ_{Q(a)}(c(z))`, where `Q(a)` are the torus parameters `(R(a) + 2, θ(a))` and `c(z)` the
  cylinder coordinates of `z`; it involves only the smooth branch `θ`.
* **`gwIsoQG_OF_read`**: the reading of `k' ∈ M(Ψ', Ψ)` at `t ∈ T`, through
  `sh_{m(a)} ∘ Φ_a` (`gwIsoPb_IsTorPtB`), is `g t`; through `Φ_a` alone it would be
  `sh_{-m(a)}(g t)`, `a` the gluing parameter of its target.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The shear on `T` -/

section Shear

/-- **The integer `m(a) = θ(a) - ϑ(a)`**: `θ` the branch of the twist near `a₀`
(`gwIsoPa_theta`), `ϑ(a)` the twist of `S_a`. -/
def gwIsoQG_m (a₀ a : ℂ) : ℤ := round (gwIsoPa_theta a₀ a - glTwist a)

variable {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2)

include ha0 ha in
/-- `gwIsoPa_m` is `m(a)`. -/
lemma gwIsoQG_m_eq {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) :
    gwIsoPa_m ha0 ha ha0' ha' = gwIsoQG_m a₀ a := by
  have hs : (gwIsoO_P a₀ (gwIsoPa_shape a₀ a)).ϑ =
      (gwIsoT_P a).ϑ + ((gwIsoPa_m ha0 ha ha0' ha' : ℤ) : ℝ) :=
    (gwIsoPa_P_rel ha0 ha ha0' ha').2.choose_spec
  have e : ((gwIsoPa_m ha0 ha ha0' ha' : ℤ) : ℝ) = gwIsoPa_theta a₀ a - glTwist a := by
    have h1 : (gwIsoO_P a₀ (gwIsoPa_shape a₀ a)).ϑ = glTwist a₀ +
        (gwIsoPa_theta a₀ a - gwIsoPa_theta a₀ a₀) := rfl
    have h2 : (gwIsoT_P a).ϑ = glTwist a := rfl
    have h3 := gwIsoPa_theta_self ha0
    linarith
  unfold gwIsoQG_m
  rw [← e, round_intCast]

/-- **The shear maps `κ_P` to `κ_Q`** when `L_P = L_Q` and `ϑ_Q = ϑ_P + m`. -/
lemma gwIsoQG_sh_kap {P Q : GwIsoTP} (hL : P.L = Q.L) {m : ℤ} (hϑ : Q.ϑ = P.ϑ + m)
    (c : ℝ × S1) :
    (gwIsoPa_sh m (gwIsoT_kap P c) : GwIsoTor Q) = gwIsoT_kap Q c := by
  obtain ⟨s, t⟩ := c
  change (((s / P.L : ℝ) : UnitAddCircle),
      t - ((P.ϑ * (s / P.L) : ℝ) : UnitAddCircle) - m • ((s / P.L : ℝ) : UnitAddCircle)) =
    (((s / Q.L : ℝ) : UnitAddCircle), t - ((Q.ϑ * (s / Q.L) : ℝ) : UnitAddCircle))
  rw [← AddCircle.coe_zsmul, hϑ, ← hL, sub_sub, ← AddCircle.coe_add, zsmul_eq_mul]
  congr 3
  ring

/-- `sh_{-m} ∘ sh_m = id`. -/
lemma gwIsoQG_sh_neg (m : ℤ) (x : UnitAddCircle × UnitAddCircle) :
    gwIsoPa_sh (-m) (gwIsoPa_sh m x) = x :=
  gwIsoPa_sh_sh m x

include ha0 ha in
/-- **`φ_a` read on `T`**: `Φ_{a₀}(φ_a x) = sh_{m(a)}(Φ_a x)`. -/
lemma gwIsoQG_Phi_isoShape {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (x : gwIsoT_Sa a) :
    (gwIsoT_Phi a₀ ((gwIsoPa_isoShape ha0 ha ha0' ha').φ x) : GwIsoPaT) =
      gwIsoPa_sh (gwIsoQG_m a₀ a) (gwIsoT_Phi a x) := by
  change gwIsoO_e ha0 ha (gwIsoO_P a₀ (gwIsoPa_shape a₀ a))
    ((gwIsoO_e ha0 ha (gwIsoO_P a₀ (gwIsoPa_shape a₀ a))).symm
      (gwIsoPa_torMapA ha0 ha ha0' ha' (gwIsoT_e ha0' ha' x))) = _
  rw [Equiv.apply_symm_apply, ← gwIsoQG_m_eq ha0 ha ha0' ha']
  rfl

/-- **The reading of a core point**: `κ_{Q(a)}(c(z))`, with the torus parameters
`Q(a) = (R(a₀) + 2 + Re τ̃(a), ϑ(a₀) + Im τ̃(a))` and the cylinder coordinates
`c(z) = q(χ(z)) + (1, 0)`. -/
def gwIsoQG_Fr (a₀ a : ℂ) (z : S2) : GwIsoPaT :=
  gwIsoT_kap (gwIsoO_P a₀ (gwIsoPa_shape a₀ a))
    ((gwIsoT_q (nodeU_chart z)).1 + 1, (gwIsoT_q (nodeU_chart z)).2)

include ha0 ha in
/-- **On the core, `sh_{m(a)} ∘ Φ_a` is `κ_{Q(a)} ∘ c`**: the twist `ϑ(a)` drops out. -/
lemma gwIsoQG_sh_core {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (p : gwIsoT_Core) :
    (gwIsoPa_sh (gwIsoQG_m a₀ a) (gwIsoT_Phi a (Sum.inl p)) : GwIsoPaT) =
      gwIsoQG_Fr a₀ a p.1 := by
  rw [← gwIsoQG_m_eq ha0 ha ha0' ha']
  exact gwIsoQG_sh_kap (gwIsoPa_P_rel ha0 ha ha0' ha').1
    (gwIsoPa_P_rel ha0 ha ha0' ha').2.choose_spec _

end Shear

/-! ## 2. The transitions `Ψ → Ψ'` on the torus -/

section Mor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "KO" => ScSplicing.core (gwIsoIU_splicing S j hD hF hδ0 hβ ha1)
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "GO" => gwIsoG_obj om hD hS hβ
local notation "PO" => gwIsoIU_Psi om S j hD hS hF hδ0 hβ ha0 ha1
local notation "ΨF" => gwIsoPb_PsiF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨO" => gwIsoPb_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "RT" => gwIsoPa_IsTorPt ha0 (ha)
local notation "RFO" => gwIsoPa_read gwIsoTC_IsCorePt RT
local notation "ROF" => gwIsoPa_read RT (gwIsoPb_IsTorPtB a₀)
local notation "ACT" => gwIso_actG A S δ h0 hmono
local notation "WW" => gwIsoPb_w S j hD hF hβ ha0 ha1

/-- `g ∈ ℤ/2` acts on `T` by an involution. -/
lemma gwIsoQG_sgn_sgn (g : Multiplicative (ZMod 2)) (t : GwIsoPaT) :
    gwIsoPa_sgn g (gwIsoPa_sgn g t) = t := by
  unfold gwIsoPa_sgn
  split_ifs <;> simp

include hS hδ0 in
/-- **A morphism `Ψ(a, v) → Ψ'(q')` on the torus**, for any morphism `φ` of stable maps with
these ends: `a ∈ W`, `q' = (τ̃(a) - τ₀, g w(a, v))`, and `φ` reads as `t ↦ g sh_{m(a)}(t)`
from `Φ_a` to `Φ_{a₀}`. -/
theorem gwIsoQG_mor_rel_gen {a : ℂ} (hne : a ≠ 0) (hlt : ‖a‖ < 1 / 2) (v : SE 0) (q' : KO)
    (φ : GWMor om 1 3 (δ 0)) (h1 : φ.1 = GO hne hlt v) (h2 : φ.2.1 = PO q') :
    a ∈ gwIsoPa_W a₀ ∧ ∃ g : Multiplicative (ZMod 2),
      q'.1 = (gwIsoPa_shape a₀ a, ACT g 0 (WW (a, v))) ∧
      ∀ (x : φ.1.dom.S) (t : GwIsoPaT), gwIsoPa_IsTorPtF φ.1.dom x t →
        RT φ.2.1.dom (φ.2.2.φ.φ x) (gwIsoPa_sgn g (gwIsoPa_sh (gwIsoQG_m a₀ a) t)) := by
  obtain ⟨α, β', f⟩ := φ
  change α = _ at h1
  change β' = _ at h2
  subst h1 h2
  obtain ⟨hW, hb⟩ := gwIsoPb_trans_mem_W om S j hD hS hF hδ0 hβ ha0 ha1 hne hlt v q' f
  refine ⟨hW, ?_⟩
  obtain ⟨g, hφg, hu⟩ :=
    gwIsoPb_trans_section om S j hD hS hF hδ0 hβ ha0 ha1 hW.1 hlt v q' hb f
  have hDm := gwIsoMix_mem_D S j hD hS hF hδ0 hβ ha0 ha1 hW v
  obtain ⟨hW', hK2, he2⟩ := gwIsoPb_w_spec S j hD hF hβ ha0 ha1 hDm
  have hK1 : gwIsoLS_proj S j hβ hF hD a₀ (ACT g 0 q'.1.2) = ACT g 0 q'.1.2 :=
    (gwIsoLS_actG_proj S j hβ hF hD g a₀ q'.1.2).trans (congrArg (ACT g 0) q'.2.2)
  have hw : ACT g 0 q'.1.2 = WW (a, v) :=
    gwIsoPb_trans_w_unique S j hD hS hF hδ0 hβ ha0 ha1 hW.1 hlt hK1 hK2
      fun x => (hu x).trans (he2 x).symm
  refine ⟨g, Prod.ext hb ?_, fun x t hx => ?_⟩
  · change q'.1.2 = ACT g 0 (WW (a, v))
    rw [← hw, gwIsoPb_actG_invol]
  · obtain ⟨a', ha0', ha'', hX, ht⟩ := hx
    have ea : a = a' := gwIsoTC_surf_inj hX
    subst ea
    have ht' : (gwIsoT_Phi a x : GwIsoPaT) = t := ht
    refine ⟨gwIsoO_P a₀ q'.1.1, rfl, ?_⟩
    change (gwIsoT_Phi a₀ (f.φ.φ x) : GwIsoPaT) = _
    refine (congrArg (gwIsoT_Phi a₀) (hφg x)).trans
      ((gwIsoPa_Phi_dIso ha0 (ha) g _).trans (congrArg (gwIsoPa_sgn g) ?_))
    rw [gwIsoQG_Phi_isoShape ha0 (ha) hne hlt x, ht']

include hS hδ0 in
/-- **Every `k ∈ M(Ψ, Ψ')` is `g_{a₀} ∘ φ_a`, read on `T`**: with `(a, v) = s(k)`,
`t(k) = (τ̃(a) - τ₀, g w(a, v))` and `Φ_{a₀}(k x) = g sh_{m(a)}(Φ_a x)`. -/
theorem gwIsoQG_mor_rel (k : (ΨF).Trans (ΨO)) :
    k.src.down.1.1 ∈ gwIsoPa_W a₀ ∧ ∃ g : Multiplicative (ZMod 2),
      k.tgt.down.1 = (gwIsoPa_shape a₀ k.src.down.1.1, ACT g 0 (WW k.src.down.1)) ∧
      ∀ (x : k.mor.1.1.dom.S) (t : GwIsoPaT), gwIsoPa_IsTorPtF k.mor.1.1.dom x t →
        RT k.mor.1.2.1.dom (k.mor.1.2.2.φ.φ x)
          (gwIsoPa_sgn g (gwIsoPa_sh (gwIsoQG_m a₀ k.src.down.1.1) t)) := by
  have f0 := ((gwIsoPa_trans_exists_iff k.src k.tgt).1 ⟨k, rfl, rfl⟩).some
  have hne := gwIsoPb_FO_ne om S j hD hS hF hδ0 hδ hβ ha0 ha1 k.src k.tgt f0
  have hlt := gwIsoLG_core_lt S j hD hF hδ0 hβ k.src.down.2
  have e : k.mor.1.1 = GO hne hlt k.src.down.1.2 :=
    (gwIsoPa_mor_src k).trans (gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ hne)
  exact gwIsoQG_mor_rel_gen om S j hD hS hF hδ0 hβ ha0 ha1 hne hlt k.src.down.1.2 k.tgt.down
    k.mor.1 e (gwIsoPa_mor_tgt k)

/-- A core point `z` of `S_a` reads as `Φ_a(z)`. -/
lemma gwIsoQG_core_torF {X : NodalSurface 1} {a : ℂ} {ha0' : a ≠ 0} {ha' : ‖a‖ < 1 / 2}
    (hX : X = gwIsoT_surf ha0' ha') {x : X.S} {z : S2} (hx : gwIsoTC_IsCorePt X x z) :
    ∃ hz : z ∈ gwIsoTC_core,
      gwIsoPa_IsTorPtF X x (gwIsoT_Phi a (Sum.inl ⟨z, hz⟩ : gwIsoT_Sa a)) := by
  subst hX
  obtain ⟨hz, e⟩ := gwIsoPa_IsCorePt_surf hx
  subst e
  exact ⟨hz, gwIsoPa_IsTorPtF_of_eq rfl _⟩

include hS hδ0 in
/-- **The reading of `k ∈ M(Ψ, Ψ')` on the core**: `z ↦ g κ_{Q(a)}(c(z))`, `(a, v) = s(k)`,
which involves only the smooth branch `θ` of the twist. -/
theorem gwIsoQG_FO_read (k : (ΨF).Trans (ΨO)) :
    k.src.down.1.1 ∈ gwIsoPa_W a₀ ∧ ∃ g : Multiplicative (ZMod 2),
      k.tgt.down.1 = (gwIsoPa_shape a₀ k.src.down.1.1, ACT g 0 (WW k.src.down.1)) ∧
      ∀ z ∈ gwIsoTC_core, RFO k.mor.1 z = gwIsoPa_sgn g (gwIsoQG_Fr a₀ k.src.down.1.1 z) := by
  obtain ⟨hW, g, htgt, hrel⟩ := gwIsoQG_mor_rel om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
  refine ⟨hW, g, htgt, fun z hz => ?_⟩
  have f0 := ((gwIsoPa_trans_exists_iff k.src k.tgt).1 ⟨k, rfl, rfl⟩).some
  have hne := gwIsoPb_FO_ne om S j hD hS hF hδ0 hδ hβ ha0 ha1 k.src k.tgt f0
  have hlt := gwIsoLG_core_lt S j hD hF hδ0 hβ k.src.down.2
  have hX : k.mor.1.1.dom = gwIsoT_surf hne hlt :=
    congrArg StableMap.dom ((gwIsoPa_mor_src k).trans
      (gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ hne))
  obtain ⟨x, hx, hy⟩ := gwIsoPc_FO_val om S j hD hS hF hδ0 hδ hβ ha0 ha1 k hz
  obtain ⟨hz', hxt⟩ := gwIsoQG_core_torF hX hx
  have h2 := hrel x _ hxt
  rw [gwIsoPa_IsTorPt_val ha0 (ha) hy h2,
    gwIsoQG_sh_core ha0 (ha) hne hlt ⟨z, hz'⟩]

include hS hδ0 in
/-- **The reading of `k' ∈ M(Ψ', Ψ)` on `T`**: `t ↦ g t`, `(a, v) = t(k')`, with
`s(k') = (τ̃(a) - τ₀, g w(a, v))`. Read through `Φ_a` alone it is `t ↦ sh_{-m(a)}(g t)`; the
shear `sh_{m(a)}` of `gwIsoPb_IsTorPtB` cancels it. -/
theorem gwIsoQG_OF_read (k' : (ΨO).Trans (ΨF)) :
    k'.tgt.down.1.1 ∈ gwIsoPa_W a₀ ∧ ∃ g : Multiplicative (ZMod 2),
      k'.src.down.1 = (gwIsoPa_shape a₀ k'.tgt.down.1.1, ACT g 0 (WW k'.tgt.down.1)) ∧
      ∀ t : GwIsoPaT, ROF k'.mor.1 t = gwIsoPa_sgn g t := by
  obtain ⟨hW, g, htgt, hrel⟩ := gwIsoQG_mor_rel om S j hD hS hF hδ0 hδ hβ ha0 ha1 k'.inv
  refine ⟨hW, g, htgt, fun t => ?_⟩
  have f0 := ((gwIsoPa_trans_exists_iff k'.inv.src k'.inv.tgt).1 ⟨k'.inv, rfl, rfl⟩).some
  have hne := gwIsoPb_FO_ne om S j hD hS hF hδ0 hδ hβ ha0 ha1 k'.inv.src k'.inv.tgt f0
  have hlt := gwIsoLG_core_lt S j hD hF hδ0 hβ k'.inv.src.down.2
  have hX : k'.inv.mor.1.1.dom = gwIsoT_surf hne hlt :=
    congrArg StableMap.dom ((gwIsoPa_mor_src k'.inv).trans
      (gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ hne))
  obtain ⟨x, hx, hy⟩ := gwIsoPc_OF_val om S j hD hS hF hδ0 hδ hβ ha0 ha1 k' t
  have ev := gwIsoPb_IsTorPtB_val hy (gwIsoPb_IsTorPtB_of_eq a₀ hX (k'.mor.1.2.2.φ.φ x))
  have h2 := hrel (k'.mor.1.2.2.φ.φ x) _ (gwIsoPa_IsTorPtF_of_eq hX (k'.mor.1.2.2.φ.φ x))
  have e1 : k'.inv.mor.1.2.2.φ.φ (k'.mor.1.2.2.φ.φ x) = x :=
    k'.mor.1.2.2.φ.symm_apply_apply x
  rw [e1] at h2
  have e3 := gwIsoPa_IsTorPt_val ha0 (ha) hx h2
  calc ROF k'.mor.1 t = gwIsoPa_sgn g (gwIsoPa_sgn g (ROF k'.mor.1 t)) :=
        (gwIsoQG_sgn_sgn g _).symm
    _ = gwIsoPa_sgn g t := by
        rw [ev]
        exact congrArg (gwIsoPa_sgn g) e3.symm

end Mor

end GWMemoir
