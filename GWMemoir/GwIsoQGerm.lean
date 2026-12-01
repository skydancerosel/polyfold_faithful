import GWMemoir.GwIsoQGermInv

/-!
# Existence of the mixed transition germs at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (core-smoothness,
pp. 27–28), Theorem 3.13 (pp. 69–70), for the pair `{Ψ = gwIsoLF_unif, Ψ' = gwIsoO_unif}` on
`gwIsoPb_cat`: `gwIsoPairClosed_MixedExists`.

* `gwIsoQG_T0`, `gwIsoQG_G0`: the transition map `T` on `V = {a ∈ W}` and its inverse `G` on
  `{σ ∈ Σ}`, both sc-smooth (`gwIsoQG_T0_smooth`, `gwIsoQG_G0_smooth`).
* `gwIsoQG_germ h g₀`: the germ through `h ∈ M(Ψ, Ψ')`, the unique morphism over `q` with
  reading `g₀ κ_{Q(a)}`; `gwIsoQG_germ_diffeo`, `gwIsoQG_germ_cs`.
* **`gwIsoQG_FO_exists`**: every `h ∈ M(Ψ, Ψ')` extends to a core-smooth germ.
* `gwIsoQG_m_eventually`: the shear index `m(a)` is locally constant off the negative real axis.
* **`gwIsoQG_OF_exists_all`**: every `h' ∈ M(Ψ', Ψ)` extends to the core-smooth germ
  `p ↦ Φ(G(p))⁻¹`, for every `a₀ ≠ 0` with `|a₀| < a₁`.
* **`gwIsoQG_mixedExists_all`**: `gwIsoPairClosed_MixedExists` for every such `a₀`.
* `gwIsoQG_OF_exists`, `gwIsoQG_mixedExists`: the same with the slit hypothesis, which is not
  used.
* `gwIsoQG_witness`: the slit hypothesis holds for `a₀ = a₁/2 > 0`; `gwIsoQG_not_slit_of_neg`:
  it does not hold for negative real `a₀`.

Reading of the OF germ: through `sh_{m(a)} ∘ Φ_a` (`gwIsoPb_IsTorPtB`), `m(a) =
round(θ(a) - ϑ(a))`, it is `t ↦ g t`. Through `Φ_a` alone it would be `t ↦ sh_{-m(a)}(g t)`,
and `ϑ` jumps by one across the negative real axis.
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

lemma gwIsoQG_sgn_ne {g g₀ : Multiplicative (ZMod 2)} (h : g ≠ g₀) (t : GwIsoPaT) :
    gwIsoPa_sgn g₀ t = -gwIsoPa_sgn g t := by
  unfold gwIsoPa_sgn
  rcases gwIso_zmod2 (Multiplicative.toAdd g) with hg | hg <;>
    rcases gwIso_zmod2 (Multiplicative.toAdd g₀) with hg₀ | hg₀
  · exact (h (by rw [← ofAdd_toAdd g, ← ofAdd_toAdd g₀, hg, hg₀])).elim
  · simp [hg, hg₀]
  · simp [hg, hg₀]
  · exact (h (by rw [← ofAdd_toAdd g, ← ofAdd_toAdd g₀, hg, hg₀])).elim

lemma gwIsoQG_dite_val {α : Type*} {K : Set α} (o : K) {p : α} [Decidable (p ∈ K)]
    (hp : p ∈ K) : ((if h : p ∈ K then (⟨p, h⟩ : K) else o) : K).1 = p := by
  rw [dif_pos hp]

lemma gwIsoQG_dite_choose {α : Sort*} {P : α → Prop} (d : α) [Decidable (∃ x, P x)]
    (hq : ∃ x, P x) : P (if h : ∃ x, P x then h.choose else d) := by
  rw [dif_pos hq]
  exact hq.choose_spec

lemma gwIsoQG_diffeo_of_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]
    {P : MPolyfold X} {Q : MPolyfold Y} {f : X → Y} {g : Y → X} {U : Set X} {V V' : Set Y}
    (h : P.IsScDiffeoOn Q f g U V) (e : V' = V) : P.IsScDiffeoOn Q f g U V' := e ▸ h

lemma gwIsoQG_diffeo_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]
    {P : MPolyfold X} {Q : MPolyfold Y} {f f' : X → Y} {g : Y → X} {U : Set X} {V : Set Y}
    (h : P.IsScDiffeoOn Q f g U V) (e : EqOn f' f U) : P.IsScDiffeoOn Q f' g U V :=
  ⟨h.isScSmoothOn.congr fun x hx => (e hx).symm, h.isScSmoothOn_inv,
    fun x hx => by rw [e hx]; exact h.mapsTo hx, h.mapsTo_inv,
    fun x hx => by rw [e hx]; exact h.left_inv x hx,
    fun y hy => by rw [e (h.mapsTo_inv hy)]; exact h.right_inv y hy⟩

/-- **`m(a)` is locally constant** at every `a ∈ V` off the negative real axis: there both
`θ` and the twist `ϑ = -arg/2π` are continuous, and `θ - ϑ ∈ ℤ`. -/
lemma gwIsoQG_m_eventually {a₀ : ℂ} (ha0 : a₀ ≠ 0) {a : ℂ} (hV : a ∈ gwIsoPa_V a₀)
    (hs : a ∈ Complex.slitPlane) : ∀ᶠ a' in 𝓝 a, gwIsoQG_m a₀ a' = gwIsoQG_m a₀ a := by
  set d : ℂ → ℝ := fun a' => gwIsoPa_theta a₀ a' - glTwist a'
  have hc : ContinuousAt d a := by
    have h1 : ContinuousAt (gwIsoPa_theta a₀) a :=
      ((gwIsoPa_theta_contDiffOn a₀).continuousOn.continuousAt
        ((gwIsoPa_isOpen_V a₀).mem_nhds hV))
    have h2 : ContinuousAt glTwist a :=
      ((Complex.continuousAt_arg hs).neg).div_const _
    exact h1.sub h2
  have hd : ∀ a' : ℂ, a' ≠ 0 → ∃ n : ℤ, d a' = n := fun a' h => by
    obtain ⟨n, hn⟩ := gwIsoPa_theta_int ha0 h
    exact ⟨-n, by simp only [d, hn]; push_cast; ring⟩
  obtain ⟨n, hn⟩ := hd a (gwIsoPa_ne_zero_of_mem hV)
  have hball := hc.preimage_mem_nhds (Metric.ball_mem_nhds (d a) (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hball, (gwIsoPa_isOpen_V a₀).mem_nhds hV] with a' h1 h2
  obtain ⟨n', hn'⟩ := hd a' (gwIsoPa_ne_zero_of_mem h2)
  have h3 : |((n' - n : ℤ) : ℝ)| < 1 := by
    have := Metric.mem_ball.1 h1
    rw [Real.dist_eq, hn', hn] at this
    push_cast
    exact this
  have h4 : n' - n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  have h5 : d a' = d a := by rw [hn', hn, show n' = n by omega]
  exact congrArg round h5

section Germ

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "KK" => ScSplicing.core (gwIsoLS_splicing S j hβ hF hD hδ0)
local notation "KO" => ScSplicing.core (gwIsoIU_splicing S j hD hF hδ0 hβ ha1)
local notation "ΨF" => gwIsoPb_PsiF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨO" => gwIsoPb_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "UP" => gwIsoPb_UC om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "UF" => gwIsoPb_unifF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "UO" => gwIsoPb_unifO om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "RT" => gwIsoPa_IsTorPt ha0 (ha)
local notation "RFO" => gwIsoPa_read gwIsoTC_IsCorePt RT
local notation "ROF" => gwIsoPa_read RT (gwIsoPb_IsTorPtB a₀)
local notation "CSP" => gwIsoPb_CS om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "rFO" => gwIsoPb_rFO om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ACT" => gwIso_actG A S δ h0 hmono
local notation "WW" => gwIsoPb_w S j hD hF hβ ha0 ha1

/-! ## 1. Readings with a prescribed group element -/

include hS hδ0 in
/-- The core reading of `k ∈ M(Ψ, Ψ')` from the relation on `T`. -/
theorem gwIsoQG_FO_read_of_rel (k : (ΨF).Trans (ΨO)) (g : Multiplicative (ZMod 2))
    (hrel : ∀ (x : k.mor.1.1.dom.S) (t : GwIsoPaT), gwIsoPa_IsTorPtF k.mor.1.1.dom x t →
      RT k.mor.1.2.1.dom (k.mor.1.2.2.φ.φ x)
        (gwIsoPa_sgn g (gwIsoPa_sh (gwIsoQG_m a₀ k.src.down.1.1) t))) :
    ∀ z ∈ gwIsoTC_core, RFO k.mor.1 z = gwIsoPa_sgn g (gwIsoQG_Fr a₀ k.src.down.1.1 z) := by
  intro z hz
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
/-- **A transition `k ∈ M(Ψ, Ψ')` whose reading at `e₁` is `g₀ κ_{Q(a)}(c(e₁))`** has target
`(τ̃(a) - τ₀, g₀ w(a, v))`, reads as `g₀ κ_{Q(a)} ∘ c` on the core and as `g₀ sh_{m(a)}` on `T`. -/
theorem gwIsoQG_read_of_g (k : (ΨF).Trans (ΨO)) (g₀ : Multiplicative (ZMod 2))
    (hk : rFO k = gwIsoPa_sgn g₀ (gwIsoQG_Fr a₀ k.src.down.1.1 (pt 1))) :
    k.src.down.1.1 ∈ gwIsoPa_W a₀ ∧
      k.tgt.down.1 = (gwIsoPa_shape a₀ k.src.down.1.1, ACT g₀ 0 (WW k.src.down.1)) ∧
      (∀ z ∈ gwIsoTC_core, RFO k.mor.1 z = gwIsoPa_sgn g₀ (gwIsoQG_Fr a₀ k.src.down.1.1 z)) ∧
      ∀ (x : k.mor.1.1.dom.S) (t : GwIsoPaT), gwIsoPa_IsTorPtF k.mor.1.1.dom x t →
        RT k.mor.1.2.1.dom (k.mor.1.2.2.φ.φ x)
          (gwIsoPa_sgn g₀ (gwIsoPa_sh (gwIsoQG_m a₀ k.src.down.1.1) t)) := by
  obtain ⟨hW, g, htgt, hrel⟩ := gwIsoQG_mor_rel om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
  have hread := gwIsoQG_FO_read_of_rel om S j hD hS hF hδ0 hδ hβ ha0 ha1 k g hrel
  have hg : g = g₀ := by
    by_contra hne
    have h1 : rFO k = gwIsoPa_sgn g (gwIsoQG_Fr a₀ k.src.down.1.1 (pt 1)) :=
      hread _ gwIsoTC_pt1_core
    have h2 := gwIsoPb_FO_rne om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
    apply h2
    calc -rFO k = -gwIsoPa_sgn g₀ (gwIsoQG_Fr a₀ k.src.down.1.1 (pt 1)) := by rw [hk]
      _ = gwIsoPa_sgn g (gwIsoQG_Fr a₀ k.src.down.1.1 (pt 1)) := by
        rw [gwIsoQG_sgn_ne hne, neg_neg]
      _ = rFO k := h1.symm
  subst hg
  exact ⟨hW, htgt, hread, hrel⟩

/-! ## 2. The transition map and its inverse on the M-polyfolds -/

/-- The open set `{q : a(q) ∈ W}` of `O`. -/
def gwIsoQG_V : Set (ΨF).O := {q | q.down.1.1 ∈ gwIsoPa_W a₀}

lemma gwIsoQG_isOpen_V : IsOpen (gwIsoQG_V om S j hD hS hF hδ0 hδ hβ ha0 ha1) :=
  (gwIsoPa_isOpen_W a₀).preimage
    (continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown))

/-- The shapes `σ` with `|σ| < 1/4`, `b(σ) ∈ W` and `|b(σ)| < a₁`. -/
def gwIsoQG_Sig (a₀ : ℂ) (r : ℝ) : Set ℂ :=
  {σ | ‖σ‖ < 1 / 4 ∧ gwIsoQG_b a₀ σ ∈ gwIsoPa_W a₀ ∧ ‖gwIsoQG_b a₀ σ‖ < r}

include ha0 ha1 in
lemma gwIsoQG_isOpen_Sig : IsOpen (gwIsoQG_Sig a₀ (gwIsoKP_a1 A hF)) := by
  have h := (gwIsoQG_b_contDiffOn ha0 (ha)).continuousOn.isOpen_inter_preimage
    Metric.isOpen_ball ((gwIsoPa_isOpen_W a₀).inter
      (Metric.isOpen_ball (x := (0 : ℂ)) (ε := gwIsoKP_a1 A hF)))
  convert h using 1
  ext σ
  simp only [gwIsoQG_Sig, Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, Metric.mem_ball,
    dist_zero_right]

/-- The open set `{q' : σ(q') ∈ Σ}` of `O'`. -/
def gwIsoQG_Im : Set (ΨO).O := {q' | q'.down.1.1 ∈ gwIsoQG_Sig a₀ (gwIsoKP_a1 A hF)}

lemma gwIsoQG_isOpen_Im : IsOpen (gwIsoQG_Im om S j hD hS hF hδ0 hδ hβ ha0 ha1) :=
  (gwIsoQG_isOpen_Sig (ha0 := ha0) (ha1 := ha1)).preimage
    (continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown))

include hS hδ0 in
lemma gwIsoQG_tmap_mem {q : (ΨF).O} (hq : q ∈ gwIsoQG_V om S j hD hS hF hδ0 hδ hβ ha0 ha1) :
    gwIsoPb_tmap S j hD hF hβ ha0 ha1 q.down.1 ∈ KO := by
  have hDm := gwIsoMix_mem_D S j hD hS hF hδ0 hβ ha0 ha1 hq q.down.1.2
  obtain ⟨-, hK2, -⟩ := gwIsoPb_w_spec S j hD hF hβ ha0 ha1 hDm
  exact ⟨hq.2.2, hK2⟩

/-- **The transition map** `q ↦ (τ̃(a) - τ₀, w(a, v))` on `O`. -/
def gwIsoQG_T0 (q : (ΨF).O) : (ΨO).O := by
  classical
  exact ULift.up (if h : gwIsoPb_tmap S j hD hF hβ ha0 ha1 q.down.1 ∈ KO then ⟨_, h⟩
    else gwIsoIU_o0 S j hD hF hδ0 hβ ha1)

lemma gwIsoQG_T0_down {q : (ΨF).O} (hq : q ∈ gwIsoQG_V om S j hD hS hF hδ0 hδ hβ ha0 ha1) :
    (gwIsoQG_T0 om S j hD hS hF hδ0 hδ hβ ha0 ha1 q).down.1 =
      gwIsoPb_tmap S j hD hF hβ ha0 ha1 q.down.1 := by
  unfold gwIsoQG_T0
  classical
  exact gwIsoQG_dite_val _ (gwIsoQG_tmap_mem om S j hD hS hF hδ0 hδ hβ ha0 ha1 hq)

/-- The reverse map `(σ, w) ↦ (b(σ), Q_{b(σ)} w)` of the ambient spaces. -/
def gwIsoQG_Gt (p : ℂ × SE 0) : ℂ × SE 0 :=
  (gwIsoQG_b a₀ p.1, gwIsoQRS_rev hD hS hF hβ ha0 ha1 (gwIsoQG_b a₀ p.1, p.2))

include hS hδ0 in
lemma gwIsoQG_Gt_spec {q' : (ΨO).O} (hq' : q' ∈ gwIsoQG_Im om S j hD hS hF hδ0 hδ hβ ha0 ha1) :
    ∃ v : SE 0, (gwIsoQG_b a₀ q'.down.1.1, v) ∈ KK ∧
      WW (gwIsoQG_b a₀ q'.down.1.1, v) = q'.down.1.2 ∧
      gwIsoQG_Gt hD hS hF hβ ha0 ha1 q'.down.1 = (gwIsoQG_b a₀ q'.down.1.1, v) := by
  obtain ⟨-, hbW, hb1⟩ := hq'
  obtain ⟨v, hvK, hvw⟩ := gwIsoQG_w_surj S j hD hS hF hδ0 hβ ha0 ha1 hbW hb1 q'.down.2.2
  refine ⟨v, hvK, hvw, ?_⟩
  change (_, gwIsoQRS_rev hD hS hF hβ ha0 ha1 (gwIsoQG_b a₀ q'.down.1.1, q'.down.1.2)) = _
  rw [← hvw, gwIsoQRS_rev_w S j hD hS hF hδ0 hβ ha0 ha1 hbW hvK]

/-- **The inverse of the transition map** on `O'`. -/
def gwIsoQG_G0 (q' : (ΨO).O) : (ΨF).O := by
  classical
  exact ULift.up (if h : gwIsoQG_Gt hD hS hF hβ ha0 ha1 q'.down.1 ∈ KK then ⟨_, h⟩
    else gwIsoLF_o0 S j hD hF hδ0 hβ)

lemma gwIsoQG_G0_down {q' : (ΨO).O}
    (hq' : q' ∈ gwIsoQG_Im om S j hD hS hF hδ0 hδ hβ ha0 ha1) :
    (gwIsoQG_G0 om S j hD hS hF hδ0 hδ hβ ha0 ha1 q').down.1 =
      gwIsoQG_Gt hD hS hF hβ ha0 ha1 q'.down.1 := by
  obtain ⟨v, hvK, -, he⟩ := gwIsoQG_Gt_spec om S j hD hS hF hδ0 hδ hβ ha0 ha1 hq'
  unfold gwIsoQG_G0
  classical
  exact gwIsoQG_dite_val _ (by rw [he]; exact hvK)

lemma gwIsoQG_G0_T0 {q : (ΨF).O} (hq : q ∈ gwIsoQG_V om S j hD hS hF hδ0 hδ hβ ha0 ha1) :
    gwIsoQG_G0 om S j hD hS hF hδ0 hδ hβ ha0 ha1
      (gwIsoQG_T0 om S j hD hS hF hδ0 hδ hβ ha0 ha1 q) = q := by
  have hT := gwIsoQG_T0_down om S j hD hS hF hδ0 hδ hβ ha0 ha1 hq
  have hIm : gwIsoQG_T0 om S j hD hS hF hδ0 hδ hβ ha0 ha1 q ∈
      gwIsoQG_Im om S j hD hS hF hδ0 hδ hβ ha0 ha1 := by
    change (gwIsoQG_T0 om S j hD hS hF hδ0 hδ hβ ha0 ha1 q).down.1.1 ∈
      gwIsoQG_Sig a₀ (gwIsoKP_a1 A hF)
    rw [hT]
    have e := gwIsoQG_b_shape ha0 q.down.1.1
    refine ⟨hq.2.2, ?_, ?_⟩
    · change gwIsoQG_b a₀ (gwIsoPa_shape a₀ q.down.1.1) ∈ gwIsoPa_W a₀
      rw [e]
      exact hq
    · change ‖gwIsoQG_b a₀ (gwIsoPa_shape a₀ q.down.1.1)‖ < gwIsoKP_a1 A hF
      rw [e]
      exact ((gwIsoLS_core_iff S j hβ hF hD hδ0 _ _).1 q.down.2).1
  have hG := gwIsoQG_G0_down om S j hD hS hF hδ0 hδ hβ ha0 ha1 hIm
  refine ULift.ext _ _ (Subtype.ext ?_)
  rw [hG, hT]
  change (gwIsoQG_b a₀ (gwIsoPa_shape a₀ q.down.1.1),
    gwIsoQRS_rev hD hS hF hβ ha0 ha1 (gwIsoQG_b a₀ (gwIsoPa_shape a₀ q.down.1.1),
      WW q.down.1)) = q.down.1
  rw [gwIsoQG_b_shape ha0]
  exact Prod.ext rfl (gwIsoQRS_rev_w S j hD hS hF hδ0 hβ ha0 ha1 hq q.down.2)

lemma gwIsoQG_T0_G0 {q' : (ΨO).O}
    (hq' : q' ∈ gwIsoQG_Im om S j hD hS hF hδ0 hδ hβ ha0 ha1) :
    gwIsoQG_T0 om S j hD hS hF hδ0 hδ hβ ha0 ha1
      (gwIsoQG_G0 om S j hD hS hF hδ0 hδ hβ ha0 ha1 q') = q' := by
  obtain ⟨v, hvK, hvw, he⟩ := gwIsoQG_Gt_spec om S j hD hS hF hδ0 hδ hβ ha0 ha1 hq'
  have hG := gwIsoQG_G0_down om S j hD hS hF hδ0 hδ hβ ha0 ha1 hq'
  rw [he] at hG
  have hV : gwIsoQG_G0 om S j hD hS hF hδ0 hδ hβ ha0 ha1 q' ∈
      gwIsoQG_V om S j hD hS hF hδ0 hδ hβ ha0 ha1 := by
    change (gwIsoQG_G0 om S j hD hS hF hδ0 hδ hβ ha0 ha1 q').down.1.1 ∈ gwIsoPa_W a₀
    rw [hG]
    exact hq'.2.1
  have hT := gwIsoQG_T0_down om S j hD hS hF hδ0 hδ hβ ha0 ha1 hV
  refine ULift.ext _ _ (Subtype.ext ?_)
  rw [hT, hG]
  change (gwIsoPa_shape a₀ (gwIsoQG_b a₀ q'.down.1.1), WW (gwIsoQG_b a₀ q'.down.1.1, v)) = _
  rw [gwIsoQG_shape_b ha0 (ha) hq'.1, hvw]

include hS hδ0 in
lemma gwIsoQG_T0_smooth :
    (ΨF).P.IsScSmoothOn (ΨO).P (gwIsoQG_T0 om S j hD hS hF hδ0 hδ hβ ha0 ha1)
      (gwIsoQG_V om S j hD hS hF hδ0 hδ hβ ha0 ha1) :=
  saC_isScSmoothOn_retract (gwIsoLS_isScRetract_core S j hβ hF hD hδ0)
    (gwIsoLF_o0 S j hD hF hδ0 hβ) (gwIsoIU_isScRetract_core S j hD hF hδ0 hβ ha1)
    (gwIsoIU_o0 S j hD hF hδ0 hβ ha1) (gwIsoQG_isOpen_V om S j hD hS hF hδ0 hδ hβ ha0 ha1)
    (isScDomain_famDom (gwIsoPa_isOpen_W a₀))
    (gwIsoQW_tmap_scSmooth S j hD hS hF hδ0 hβ ha0 ha1) (fun _ hx => hx)
    (fun _ hx => gwIsoQG_T0_down om S j hD hS hF hδ0 hδ hβ ha0 ha1 hx)

lemma gwIsoQG_Gt_scSmooth :
    IsScSmooth (E := (ScBanach.const ℂ).prod SE) (F := (ScBanach.const ℂ).prod SE)
      (famDom SE (gwIsoQG_Sig a₀ (gwIsoKP_a1 A hF))) (gwIsoQG_Gt hD hS hF hβ ha0 ha1) := by
  have hU := isScDomain_famDom (X := SE) (gwIsoQG_isOpen_Sig (ha0 := ha0) (ha1 := ha1))
  have hb : IsScSmooth (E := (ScBanach.const ℂ).prod SE) (F := ScBanach.const ℂ)
      (famDom SE (gwIsoQG_Sig a₀ (gwIsoKP_a1 A hF))) (fun p => gwIsoQG_b a₀ p.1) := by
    refine IsScSmooth.of_contDiffOn_finiteDimensional hU ?_
    refine (gwIsoQG_b_contDiffOn ha0 (ha)).comp contDiff_fst.contDiffOn fun p hp => ?_
    simpa using hp.1
  have hpair := hb.scPair hU ((ScBanach.prodSndOp (ScBanach.const ℂ) SE).isScSmooth hU)
  have hrev := IsScSmooth.comp hU (isScDomain_famDom (gwIsoPa_isOpen_W a₀))
    (gwIsoQRS_rev_scSmooth hD hS hF hβ ha0 ha1) hpair fun p hp => hp.2.1
  exact hb.scPair hU hrev

lemma gwIsoQG_G0_smooth :
    (ΨO).P.IsScSmoothOn (ΨF).P (gwIsoQG_G0 om S j hD hS hF hδ0 hδ hβ ha0 ha1)
      (gwIsoQG_Im om S j hD hS hF hδ0 hδ hβ ha0 ha1) :=
  saC_isScSmoothOn_retract (gwIsoIU_isScRetract_core S j hD hF hδ0 hβ ha1)
    (gwIsoIU_o0 S j hD hF hδ0 hβ ha1) (gwIsoLS_isScRetract_core S j hβ hF hD hδ0)
    (gwIsoLF_o0 S j hD hF hδ0 hβ) (gwIsoQG_isOpen_Im om S j hD hS hF hδ0 hδ hβ ha0 ha1)
    (isScDomain_famDom (gwIsoQG_isOpen_Sig (ha0 := ha0) (ha1 := ha1)))
    (gwIsoQG_Gt_scSmooth hD hS hF hβ ha0 ha1) (fun _ hx => hx)
    (fun _ hx => gwIsoQG_G0_down om S j hD hS hF hδ0 hδ hβ ha0 ha1 hx)

lemma gwIsoQG_T0_mem_Im {q : (ΨF).O} (hq : q ∈ gwIsoQG_V om S j hD hS hF hδ0 hδ hβ ha0 ha1) :
    gwIsoQG_T0 om S j hD hS hF hδ0 hδ hβ ha0 ha1 q ∈
      gwIsoQG_Im om S j hD hS hF hδ0 hδ hβ ha0 ha1 := by
  have hT := gwIsoQG_T0_down om S j hD hS hF hδ0 hδ hβ ha0 ha1 hq
  change (gwIsoQG_T0 om S j hD hS hF hδ0 hδ hβ ha0 ha1 q).down.1.1 ∈
    gwIsoQG_Sig a₀ (gwIsoKP_a1 A hF)
  rw [hT]
  have e := gwIsoQG_b_shape ha0 q.down.1.1
  refine ⟨hq.2.2, ?_, ?_⟩
  · change gwIsoQG_b a₀ (gwIsoPa_shape a₀ q.down.1.1) ∈ gwIsoPa_W a₀
    rw [e]
    exact hq
  · change ‖gwIsoQG_b a₀ (gwIsoPa_shape a₀ q.down.1.1)‖ < gwIsoKP_a1 A hF
    rw [e]
    exact ((gwIsoLS_core_iff S j hβ hF hD hδ0 _ _).1 q.down.2).1

lemma gwIsoQG_G0_mem_V {q' : (ΨO).O}
    (hq' : q' ∈ gwIsoQG_Im om S j hD hS hF hδ0 hδ hβ ha0 ha1) :
    gwIsoQG_G0 om S j hD hS hF hδ0 hδ hβ ha0 ha1 q' ∈
      gwIsoQG_V om S j hD hS hF hδ0 hδ hβ ha0 ha1 := by
  obtain ⟨v, -, -, he⟩ := gwIsoQG_Gt_spec om S j hD hS hF hδ0 hδ hβ ha0 ha1 hq'
  have hG := gwIsoQG_G0_down om S j hD hS hF hδ0 hδ hβ ha0 ha1 hq'
  rw [he] at hG
  change (gwIsoQG_G0 om S j hD hS hF hδ0 hδ hβ ha0 ha1 q').down.1.1 ∈ gwIsoPa_W a₀
  rw [hG]
  exact hq'.2.1

/-- `ℤ/2` acts on `O'` by `g ∗ (σ, w) = (σ, g w)`; it preserves `{σ ∈ Σ}`. -/
lemma gwIsoQG_smul_mem_Im (g : (ΨO).G) {q' : (ΨO).O}
    (hq' : q' ∈ gwIsoQG_Im om S j hD hS hF hδ0 hδ hβ ha0 ha1) :
    g • q' ∈ gwIsoQG_Im om S j hD hS hF hδ0 hδ hβ ha0 ha1 := hq'

/-! ## 3. The germ through a transition `h ∈ M(Ψ, Ψ')` -/

/-- `g₀ ∈ ℤ/2` as an element of the group of `Ψ'`. -/
def gwIsoQG_gO (g₀ : Multiplicative (ZMod 2)) : (ΨO).G := ULift.up g₀

/-- The transitions from `q` whose reading at `e₁` is `g₀ κ_{Q(a)}(c(e₁))`. -/
def gwIsoQG_good (g₀ : Multiplicative (ZMod 2)) (q : (ΨF).O) (k : (ΨF).Trans (ΨO)) : Prop :=
  k.src = q ∧ rFO k = gwIsoPa_sgn g₀ (gwIsoQG_Fr a₀ q.down.1.1 (pt 1))

include hS hδ0 in
lemma gwIsoQG_exists_good (g₀ : Multiplicative (ZMod 2)) {q : (ΨF).O}
    (hq : q ∈ gwIsoQG_V om S j hD hS hF hδ0 hδ hβ ha0 ha1) :
    ∃ k, gwIsoQG_good om S j hD hS hF hδ0 hδ hβ ha0 ha1 g₀ q k := by
  have hne := gwIsoPa_W_ne hq
  have hDm := gwIsoMix_mem_D S j hD hS hF hδ0 hβ ha0 ha1 hq q.down.1.2
  set q' := gwIsoQG_T0 om S j hD hS hF hδ0 hδ hβ ha0 ha1 q
  have hT := gwIsoQG_T0_down om S j hD hS hF hδ0 hδ hβ ha0 ha1 hq
  have hiso := (gwIsoPb_trans_graph om S j hD hS hF hδ0 hβ ha0 ha1 hq q.down.1.2 q'.down).2
    ⟨hDm, Or.inl hT⟩
  have e : ((ΨF).obj q).1 = _ := gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := q.down) hne
  have hiso' : Nonempty (StableMap.Iso ((ΨF).obj q).1 ((ΨO).obj q').1) := by
    rw [e]
    exact hiso
  obtain ⟨k, hks, -⟩ := (gwIsoPa_trans_exists_iff q q').2 hiso'
  obtain ⟨-, g, -, hrel⟩ := gwIsoQG_mor_rel om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
  have hread := gwIsoQG_FO_read_of_rel om S j hD hS hF hδ0 hδ hβ ha0 ha1 k g hrel
    (pt 1) gwIsoTC_pt1_core
  rw [hks] at hread
  by_cases hg : g = g₀
  · subst hg
    exact ⟨k, hks, hread⟩
  · refine ⟨transl gwIsoTS_σ k, hks, ?_⟩
    rw [gwIsoPb_FO_tr om S j hD hS hF hδ0 hδ hβ ha0 ha1 k, gwIsoQG_sgn_ne hg]
    exact congrArg Neg.neg hread

include hS hδ0 in
lemma gwIsoQG_good_unique {g₀ : Multiplicative (ZMod 2)} {q : (ΨF).O} {k k' : (ΨF).Trans (ΨO)}
    (hk : gwIsoQG_good om S j hD hS hF hδ0 hδ hβ ha0 ha1 g₀ q k)
    (hk' : gwIsoQG_good om S j hD hS hF hδ0 hδ hβ ha0 ha1 g₀ q k') : k' = k := by
  rcases gwIsoPa_two_of_transl gwIsoTS_G_cases _
    (gwIsoPb_FO_tr om S j hD hS hF hδ0 hδ hβ ha0 ha1) k k' (hk'.1.trans hk.1.symm) with e | e
  · exact e
  · exact ((gwIsoPb_FO_rne om S j hD hS hF hδ0 hδ hβ ha0 ha1 k)
      ((e.symm.trans hk'.2).trans hk.2.symm)).elim

/-- **The germ through `h`**: at `q ∈ V`, the transition from `q` with reading
`g₀ κ_{Q(a)}(c(e₁))` at `e₁`. -/
def gwIsoQG_germ (h : (ΨF).Trans (ΨO)) (g₀ : Multiplicative (ZMod 2)) (q : (ΨF).O) :
    (ΨF).Trans (ΨO) := by
  classical
  exact if hq : ∃ k, gwIsoQG_good om S j hD hS hF hδ0 hδ hβ ha0 ha1 g₀ q k then hq.choose
    else h

include hS hδ0 in
lemma gwIsoQG_germ_good (h : (ΨF).Trans (ΨO)) (g₀ : Multiplicative (ZMod 2)) {q : (ΨF).O}
    (hq : q ∈ gwIsoQG_V om S j hD hS hF hδ0 hδ hβ ha0 ha1) :
    gwIsoQG_good om S j hD hS hF hδ0 hδ hβ ha0 ha1 g₀ q
      (gwIsoQG_germ om S j hD hS hF hδ0 hδ hβ ha0 ha1 h g₀ q) := by
  unfold gwIsoQG_germ
  classical
  exact gwIsoQG_dite_choose _ (gwIsoQG_exists_good om S j hD hS hF hδ0 hδ hβ ha0 ha1 g₀ hq)

include hS hδ0 in
lemma gwIsoQG_germ_tgt (h : (ΨF).Trans (ΨO)) (g₀ : Multiplicative (ZMod 2)) {q : (ΨF).O}
    (hq : q ∈ gwIsoQG_V om S j hD hS hF hδ0 hδ hβ ha0 ha1) :
    (gwIsoQG_germ om S j hD hS hF hδ0 hδ hβ ha0 ha1 h g₀ q).tgt =
      gwIsoQG_gO om S j hD hS hF hδ0 hδ hβ ha0 ha1 g₀ •
        gwIsoQG_T0 om S j hD hS hF hδ0 hδ hβ ha0 ha1 q := by
  obtain ⟨hs, hr⟩ := gwIsoQG_germ_good om S j hD hS hF hδ0 hδ hβ ha0 ha1 h g₀ hq
  set k := gwIsoQG_germ om S j hD hS hF hδ0 hδ hβ ha0 ha1 h g₀ q
  rw [← hs] at hr
  obtain ⟨-, htgt, -, -⟩ := gwIsoQG_read_of_g om S j hD hS hF hδ0 hδ hβ ha0 ha1 k g₀ hr
  have hT := gwIsoQG_T0_down om S j hD hS hF hδ0 hδ hβ ha0 ha1 hq
  refine ULift.ext _ _ (Subtype.ext ?_)
  rw [htgt, hs]
  change _ = ((gwIsoQG_T0 om S j hD hS hF hδ0 hδ hβ ha0 ha1 q).down.1.1,
    ACT g₀ 0 (gwIsoQG_T0 om S j hD hS hF hδ0 hδ hβ ha0 ha1 q).down.1.2)
  rw [hT]
  rfl

include hS hδ0 in
/-- **The transition map of the germ is an sc-diffeomorphism** from `V` onto `{σ ∈ Σ}`, with
inverse `q' ↦ G₀(g₀⁻¹ q')`. -/
theorem gwIsoQG_germ_diffeo (h : (ΨF).Trans (ΨO)) (g₀ : Multiplicative (ZMod 2)) :
    (ΨF).P.IsScDiffeoOn (ΨO).P
      (fun q => (gwIsoQG_germ om S j hD hS hF hδ0 hδ hβ ha0 ha1 h g₀ q).tgt)
      (fun q' => gwIsoQG_G0 om S j hD hS hF hδ0 hδ hβ ha0 ha1
        ((gwIsoQG_gO om S j hD hS hF hδ0 hδ hβ ha0 ha1 g₀)⁻¹ • q'))
      (gwIsoQG_V om S j hD hS hF hδ0 hδ hβ ha0 ha1)
      (gwIsoQG_Im om S j hD hS hF hδ0 hδ hβ ha0 ha1) := by
  set g := gwIsoQG_gO om S j hD hS hF hδ0 hδ hβ ha0 ha1 g₀
  have htgt := fun q (hq : q ∈ gwIsoQG_V om S j hD hS hF hδ0 hδ hβ ha0 ha1) =>
    gwIsoQG_germ_tgt om S j hD hS hF hδ0 hδ hβ ha0 ha1 h g₀ hq
  refine ⟨?_, ?_, fun q hq => ?_, fun q' hq' => ?_, fun q hq => ?_, fun q' hq' => ?_⟩
  · refine (MPolyfold.IsScSmoothOn.comp ((ΨO).smooth_smul g)
      (gwIsoQG_T0_smooth om S j hD hS hF hδ0 hδ hβ ha0 ha1) (mapsTo_univ _ _)).congr
      fun q hq => (htgt q hq).symm
  · exact MPolyfold.IsScSmoothOn.comp (g := gwIsoQG_G0 om S j hD hS hF hδ0 hδ hβ ha0 ha1)
      (f := fun q' => g⁻¹ • q') (gwIsoQG_G0_smooth om S j hD hS hF hδ0 hδ hβ ha0 ha1)
      (((ΨO).smooth_smul g⁻¹).mono (gwIsoQG_isOpen_Im om S j hD hS hF hδ0 hδ hβ ha0 ha1)
        (subset_univ _))
      fun q' hq' => gwIsoQG_smul_mem_Im om S j hD hS hF hδ0 hδ hβ ha0 ha1 g⁻¹ hq'
  · rw [htgt q hq]
    exact gwIsoQG_smul_mem_Im om S j hD hS hF hδ0 hδ hβ ha0 ha1 g
      (gwIsoQG_T0_mem_Im om S j hD hS hF hδ0 hδ hβ ha0 ha1 hq)
  · exact gwIsoQG_G0_mem_V om S j hD hS hF hδ0 hδ hβ ha0 ha1
      (gwIsoQG_smul_mem_Im om S j hD hS hF hδ0 hδ hβ ha0 ha1 g⁻¹ hq')
  · rw [htgt q hq, inv_smul_smul]
    exact gwIsoQG_G0_T0 om S j hD hS hF hδ0 hδ hβ ha0 ha1 hq
  · have hq'' := gwIsoQG_smul_mem_Im om S j hD hS hF hδ0 hδ hβ ha0 ha1 g⁻¹ hq'
    change (gwIsoQG_germ om S j hD hS hF hδ0 hδ hβ ha0 ha1 h g₀
      (gwIsoQG_G0 om S j hD hS hF hδ0 hδ hβ ha0 ha1 (g⁻¹ • q'))).tgt = q'
    rw [htgt _ (gwIsoQG_G0_mem_V om S j hD hS hF hδ0 hδ hβ ha0 ha1 hq''),
      gwIsoQG_T0_G0 om S j hD hS hF hδ0 hδ hβ ha0 ha1 hq'', smul_inv_smul]

include hS hδ0 in
/-- **The germ is core-smooth**: on the core it reads as `(q, z) ↦ g₀ κ_{Q(a(q))}(c(z))`. -/
theorem gwIsoQG_germ_cs (h : (ΨF).Trans (ΨO)) (g₀ : Multiplicative (ZMod 2)) :
    CSP UF UO (gwIsoQG_germ om S j hD hS hF hδ0 hδ hβ ha0 ha1 h g₀)
      (gwIsoQG_V om S j hD hS hF hδ0 hδ hβ ha0 ha1) := by
  refine (gwIsoPc_CS_FO om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).2 ?_
  refine gwIsoQG_csFO_of om S j hD hS hF hδ0 hδ hβ ha0 ha1 _
    (gwIsoQG_isOpen_V om S j hD hS hF hδ0 hδ hβ ha0 ha1) (fun _ hq => hq) g₀ fun q hq => ?_
  obtain ⟨hs, hr⟩ := gwIsoQG_germ_good om S j hD hS hF hδ0 hδ hβ ha0 ha1 h g₀ hq
  set k := gwIsoQG_germ om S j hD hS hF hδ0 hδ hβ ha0 ha1 h g₀ q
  rw [← hs] at hr ⊢
  exact (gwIsoQG_read_of_g om S j hD hS hF hδ0 hδ hβ ha0 ha1 k g₀ hr).2.2.1

include hS hδ0 in
/-- **Existence in Theorem 3.13 for `(Ψ, Ψ')`**: every `h ∈ M(Ψ, Ψ')` extends to a
core-smooth transition germ, defined on `V = {a ∈ W}`, whose transition map
`q ↦ g₀ (τ̃(a) - τ₀, w(a, v))` is an sc-diffeomorphism onto `{σ ∈ Σ}`. -/
theorem gwIsoQG_FO_exists (h : (ΨF).Trans (ΨO)) :
    ∃ V Φ, TransGerm (UP) CSP UF UO h V Φ := by
  obtain ⟨hW0, g₀, -, hread0⟩ := gwIsoQG_FO_read om S j hD hS hF hδ0 hδ hβ ha0 ha1 h
  have hgood : gwIsoQG_good om S j hD hS hF hδ0 hδ hβ ha0 ha1 g₀ h.src h :=
    ⟨rfl, hread0 _ gwIsoTC_pt1_core⟩
  have hd := gwIsoQG_germ_diffeo om S j hD hS hF hδ0 hδ hβ ha0 ha1 h g₀
  refine ⟨gwIsoQG_V om S j hD hS hF hδ0 hδ hβ ha0 ha1,
    gwIsoQG_germ om S j hD hS hF hδ0 hδ hβ ha0 ha1 h g₀,
    gwIsoQG_isOpen_V om S j hD hS hF hδ0 hδ hβ ha0 ha1, hW0,
    gwIsoQG_good_unique om S j hD hS hF hδ0 hδ hβ ha0 ha1 hgood
      (gwIsoQG_germ_good om S j hD hS hF hδ0 hδ hβ ha0 ha1 h g₀ hW0),
    fun q hq => (gwIsoQG_germ_good om S j hD hS hF hδ0 hδ hβ ha0 ha1 h g₀ hq).1,
    ⟨fun q' : (ΨO).O => gwIsoQG_G0 om S j hD hS hF hδ0 hδ hβ ha0 ha1
      ((gwIsoQG_gO om S j hD hS hF hδ0 hδ hβ ha0 ha1 g₀)⁻¹ • q'), ?_⟩,
    gwIsoQG_germ_cs om S j hD hS hF hδ0 hδ hβ ha0 ha1 h g₀⟩
  exact gwIsoQG_diffeo_of_eq hd hd.image_eq

/-! ## 4. The germs through a transition `h' ∈ M(Ψ', Ψ)` -/

include hS hδ0 in
/-- **The reading of `k⁻¹ ∈ M(Ψ', Ψ)`** for `k ∈ M(Ψ, Ψ')` with relation `g₀ sh_{m(a)}`:
`t ↦ g₀ t` through `sh_{m(a)} ∘ Φ_a`. -/
theorem gwIsoQG_OF_read_inv (k : (ΨF).Trans (ΨO)) (g₀ : Multiplicative (ZMod 2))
    (hrel : ∀ (x : k.mor.1.1.dom.S) (t : GwIsoPaT), gwIsoPa_IsTorPtF k.mor.1.1.dom x t →
      RT k.mor.1.2.1.dom (k.mor.1.2.2.φ.φ x)
        (gwIsoPa_sgn g₀ (gwIsoPa_sh (gwIsoQG_m a₀ k.src.down.1.1) t))) (t : GwIsoPaT) :
    ROF k.inv.mor.1 t = gwIsoPa_sgn g₀ t := by
  have f0 := ((gwIsoPa_trans_exists_iff k.src k.tgt).1 ⟨k, rfl, rfl⟩).some
  have hne := gwIsoPb_FO_ne om S j hD hS hF hδ0 hδ hβ ha0 ha1 k.src k.tgt f0
  have hlt := gwIsoLG_core_lt S j hD hF hδ0 hβ k.src.down.2
  have hX : k.mor.1.1.dom = gwIsoT_surf hne hlt :=
    congrArg StableMap.dom ((gwIsoPa_mor_src k).trans
      (gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ hne))
  obtain ⟨x, hx, hy⟩ := gwIsoPc_OF_val om S j hD hS hF hδ0 hδ hβ ha0 ha1 k.inv t
  have ev := gwIsoPb_IsTorPtB_val hy (gwIsoPb_IsTorPtB_of_eq a₀ hX (k.inv.mor.1.2.2.φ.φ x))
  have h2 := hrel (k.inv.mor.1.2.2.φ.φ x) _ (gwIsoPa_IsTorPtF_of_eq hX (k.inv.mor.1.2.2.φ.φ x))
  have e1 : k.mor.1.2.2.φ.φ (k.inv.mor.1.2.2.φ.φ x) = x :=
    k.mor.1.2.2.φ.apply_symm_apply x
  rw [e1] at h2
  have e3 := gwIsoPa_IsTorPt_val ha0 (ha) hx h2
  calc ROF k.inv.mor.1 t = gwIsoPa_sgn g₀ (gwIsoPa_sgn g₀ (ROF k.inv.mor.1 t)) :=
        (gwIsoQG_sgn_sgn g₀ _).symm
    _ = gwIsoPa_sgn g₀ t := by
        rw [ev]
        exact congrArg (gwIsoPa_sgn g₀) e3.symm

include hS hδ0 in
/-- **Existence in Theorem 3.13 for `(Ψ', Ψ)`**: every `h' ∈ M(Ψ', Ψ)` extends to the
core-smooth germ `p ↦ Φ(G(p))⁻¹` on `{σ ∈ Σ}`, `Φ` the germ through `h'⁻¹`. Through
`sh_{m(a)} ∘ Φ_a` its readings are `t ↦ g₀ t`, so no condition on `a₀ ≠ 0` is needed. -/
theorem gwIsoQG_OF_exists_all (h' : (ΨO).Trans (ΨF)) :
    ∃ V Φ, TransGerm (UP) CSP UO UF h' V Φ := by
  set h := h'.inv
  obtain ⟨hW0, g₀, -, hread0⟩ := gwIsoQG_FO_read om S j hD hS hF hδ0 hδ hβ ha0 ha1 h
  have hgood : gwIsoQG_good om S j hD hS hF hδ0 hδ hβ ha0 ha1 g₀ h.src h :=
    ⟨rfl, hread0 _ gwIsoTC_pt1_core⟩
  have hd := gwIsoQG_germ_diffeo om S j hD hS hF hδ0 hδ hβ ha0 ha1 h g₀
  set Φ := gwIsoQG_germ om S j hD hS hF hδ0 hδ hβ ha0 ha1 h g₀
  set V := gwIsoQG_V om S j hD hS hF hδ0 hδ hβ ha0 ha1
  set I := gwIsoQG_Im om S j hD hS hF hδ0 hδ hβ ha0 ha1
  set ginv : (ΨO).O → (ΨF).O := fun q' => gwIsoQG_G0 om S j hD hS hF hδ0 hδ hβ ha0 ha1
      ((gwIsoQG_gO om S j hD hS hF hδ0 hδ hβ ha0 ha1 g₀)⁻¹ • q')
  have hΦ0 : Φ h.src = h := gwIsoQG_good_unique om S j hD hS hF hδ0 hδ hβ ha0 ha1 hgood
    (gwIsoQG_germ_good om S j hD hS hF hδ0 hδ hβ ha0 ha1 h g₀ hW0)
  have hsrc : ∀ q ∈ V, (Φ q).src = q := fun q hq =>
    (gwIsoQG_germ_good om S j hD hS hF hδ0 hδ hβ ha0 ha1 h g₀ hq).1
  have hI : IsOpen I := gwIsoQG_isOpen_Im om S j hD hS hF hδ0 hδ hβ ha0 ha1
  have hmem : h'.src ∈ I := by
    have : (Φ h.src).tgt ∈ I := hd.mapsTo hW0
    rwa [hΦ0] at this
  have hginv0 : ginv h'.src = h.src := by
    have e := hd.left_inv h.src hW0
    rwa [hΦ0] at e
  -- the germ `Θ = Φ⁻¹`
  have htgtΘ : EqOn (fun p => (invGerm (UP) (Ψ := UF) (Ψ' := UO) Φ ginv p).tgt) ginv I :=
    fun p hp => hsrc _ (hd.mapsTo_inv hp)
  have hdΘ := gwIsoQG_diffeo_congr hd.symm htgtΘ
  refine ⟨I, invGerm (UP) (Ψ := UF) (Ψ' := UO) Φ ginv, hI, hmem, ?_, fun p hp => ?_,
    ⟨_, gwIsoQG_diffeo_of_eq hdΘ ?_⟩, ?_⟩
  · change (Φ (ginv h'.src)).inv = h'
    rw [hginv0, hΦ0]
    exact GroupoidStr.TransitionSet.inv_inv _
  · exact hd.right_inv p hp
  · exact (image_congr htgtΘ).trans hd.symm.image_eq
  · refine (gwIsoPc_CS_OF om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ _).2 ?_
    refine gwIsoQG_csOF_of om S j hD hS hF hδ0 hδ hβ ha0 ha1 _ hI g₀ fun p hp => ⟨0, ?_⟩
    filter_upwards [hI.mem_nhds hp] with p' hp' t
    have hk := gwIsoQG_germ_good om S j hD hS hF hδ0 hδ hβ ha0 ha1 h g₀ (hd.mapsTo_inv hp')
    obtain ⟨hs, hr⟩ := hk
    set k := Φ (ginv p')
    have hr' : rFO k = gwIsoPa_sgn g₀ (gwIsoQG_Fr a₀ k.src.down.1.1 (pt 1)) := by
      rw [hs]; exact hr
    have hrel := (gwIsoQG_read_of_g om S j hD hS hF hδ0 hδ hβ ha0 ha1 k g₀ hr').2.2.2
    have e := gwIsoQG_OF_read_inv om S j hD hS hF hδ0 hδ hβ ha0 ha1 k g₀ hrel t
    change ROF k.inv.mor.1 t = _
    rw [e]
    exact (gwIsoPb_sh_zero _).symm

include hS hδ0 in
/-- **Existence in Theorem 3.13 for `(Ψ', Ψ)`**, in the form with the slit hypothesis; the
hypothesis is not used (`gwIsoQG_OF_exists_all`). -/
theorem gwIsoQG_OF_exists
    (_hslit : ∀ a ∈ gwIsoPa_W a₀, ‖a‖ < gwIsoKP_a1 A hF → a ∈ Complex.slitPlane)
    (h' : (ΨO).Trans (ΨF)) : ∃ V Φ, TransGerm (UP) CSP UO UF h' V Φ :=
  gwIsoQG_OF_exists_all om S j hD hS hF hδ0 hδ hβ ha0 ha1 h'

include hS hδ0 in
/-- **The existence clause of Theorem 3.13 for the mixed pairs** (`gwIsoPairClosed_MixedExists`),
for every `a₀ ≠ 0` with `|a₀| < a₁`. -/
theorem gwIsoQG_mixedExists_all :
    gwIsoPairClosed_MixedExists om S j hD hS hF hδ0 hδ hβ ha0 ha1 :=
  ⟨gwIsoQG_FO_exists om S j hD hS hF hδ0 hδ hβ ha0 ha1,
    gwIsoQG_OF_exists_all om S j hD hS hF hδ0 hδ hβ ha0 ha1⟩

include hS hδ0 in
/-- **The existence clause of Theorem 3.13 for the mixed pairs**, in the form with the slit
hypothesis; the hypothesis is not used (`gwIsoQG_mixedExists_all`). -/
theorem gwIsoQG_mixedExists
    (_hslit : ∀ a ∈ gwIsoPa_W a₀, ‖a‖ < gwIsoKP_a1 A hF → a ∈ Complex.slitPlane) :
    gwIsoPairClosed_MixedExists om S j hD hS hF hδ0 hδ hβ ha0 ha1 :=
  gwIsoQG_mixedExists_all om S j hD hS hF hδ0 hδ hβ ha0 ha1

end Germ

section Witness

/-- For a positive real `a₀`, every `a ∈ W(a₀)` lies off the negative real axis. -/
lemma gwIsoQG_slit_of_pos {r : ℝ} (hr : 0 < r) {a : ℂ} (h : a ∈ gwIsoPa_W (r : ℂ)) :
    a ∈ Complex.slitPlane := by
  have h1 : a / (r : ℂ) ∈ Complex.slitPlane := h.1
  rw [Complex.mem_slitPlane_iff, Complex.div_ofReal_re, Complex.div_ofReal_im] at h1
  rw [Complex.mem_slitPlane_iff]
  rcases h1 with h1 | h1
  · exact Or.inl ((div_pos_iff_of_pos_right hr).1 h1)
  · exact Or.inr fun h0 => h1 (by rw [h0, zero_div])

/-- For a negative real `a₀`, the slit hypothesis of `gwIsoQG_mixedExists` does not hold:
`a₀` itself lies in `W` with `|a₀| < a₁` and on the negative real axis. -/
lemma gwIsoQG_not_slit_of_neg {r : ℝ} (hr : r < 0) {a₁ : ℝ} (h1 : ‖(r : ℂ)‖ < a₁)
    (h2 : ‖(r : ℂ)‖ < 1 / 2) :
    ¬ ∀ a ∈ gwIsoPa_W (r : ℂ), ‖a‖ < a₁ → a ∈ Complex.slitPlane := by
  intro h
  have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne
  have := h _ (gwIsoPa_mem_W hne h2) h1
  rw [Complex.mem_slitPlane_iff, Complex.ofReal_re, Complex.ofReal_im] at this
  rcases this with h3 | h3
  · linarith
  · exact h3 rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Witness**: for every symplectic form and cut-off there are an atlas, an `R`-symmetry, a
neck, weights and `a₀ ≠ 0` for which the slit hypothesis holds, so `gwIsoQG_mixedExists`
gives the existence clause of Theorem 3.13 for the mixed pairs, and `M(Ψ, Ψ')` is not
empty. -/
theorem gwIsoQG_witness (om : SymplecticForm E E) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ)
      (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
      (∀ a ∈ gwIsoPa_W a₀, ‖a‖ < gwIsoKP_a1 A hF → a ∈ Complex.slitPlane) ∧
      gwIsoPairClosed_MixedExists om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0)
        hβ ha0 ha1 ∧
      Nonempty ((gwIsoPb_PsiF om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ
        ha0 ha1).Trans (gwIsoPb_PsiO om S j hD hS hF nodeWeights_spec.1
          (nodeWeights_spec.2.2 0) hβ ha0 ha1)) := by
  obtain ⟨A, -, ⟨S⟩, hS, hF⟩ := gwIsoKW_exists_atlas (E := E) (fun _ => (0 : E))
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  have hD := gwIsoKD_sectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hF hS
  have ha1 := gwIsoKP_a1_pos (A := A) hF
  have hr : 0 < gwIsoKP_a1 A hF / 2 := by positivity
  set a : ℂ := ((gwIsoKP_a1 A hF / 2 : ℝ) : ℂ)
  have hna : ‖a‖ = gwIsoKP_a1 A hF / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hlt : ‖a‖ < gwIsoKP_a1 A hF := by rw [hna]; linarith
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at hna; linarith
  have hslit : ∀ b ∈ gwIsoPa_W a, ‖b‖ < gwIsoKP_a1 A hF → b ∈ Complex.slitPlane :=
    fun b hb _ => gwIsoQG_slit_of_pos hr hb
  exact ⟨A, S, j, hD, hS, hF, a, ha0, hlt, hslit,
    gwIsoQG_mixedExists om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ ha0 hlt
      hslit,
    gwIsoPb_FO_nonempty om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ ha0 hlt⟩

end Witness

end GWMemoir
