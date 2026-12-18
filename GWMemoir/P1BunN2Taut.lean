import GWMemoir.P1BunN2Gen

/-!
# The hypotheses of `GWMemoir.P1BunN2Gen` for the tautological section of a splicing core

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (splicings, Theorem
2.49), Propositions 4.7, 4.23, 4.25 (pp. 102–121), read through the 2021 book, Definitions 2.6.1
(strong bundle retractions) and 3.1.4 (fillings).

Let `S = (π, X, V_S)` be a splicing with parameters in `ℂ` (`ScSplicing`), `V_S = {‖a‖ < ρ₁}`,
`π_0 = id`, and `O = K^S ∩ {‖η‖ < ρ}` an open part of its core.

* `p1btFam S`: the projections `π_a` as a family of sc-operators (`P1FibFam`): an sc-smooth
  family of linear maps preserves the levels, and on each level it is a bounded projection.
* `p1btBase S`: the retraction `(a, η) ↦ (a, π_a η)` of `{a ∈ V_S, ‖π_a η‖ < ρ}` onto `O`
  (`P1BgBase`).
* The affine maps `v ↦ T v + c` (`T` an sc-Fredholm operator, `c` smooth) have Propositions 4.7,
  4.23, 4.25 (`p1bt_aff_prop_4_7`, `p1bt_aff_prop_4_23`, `p1bt_aff_prop_4_25`).
* **`p1bt_point`**: for the bundle with fibres `π_a(X)` and the section `g(a, η) = η` (the
  tautological section of `K → O`), the hypotheses `P1BgPoint` hold at every smooth point
  `e = (a₀, η₀)` of `O`: `ker Dr_e(0) = 0 ⊕ ker π_{a₀}` (`p1bt_Dr_eq_zero_iff`), and the
  linearization of the filled section on it is `(0, w) ↦ w`, onto `ker π_{a₀}`.
* **`p1bt_isScFredholmSectionTame`**: the tautological section is sc-Fredholm with tame germs.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open Polyfold Polyfold.StrongRetr

noncomputable section

namespace GWMemoir

/-! ## 1. Affine maps -/

section Affine

variable {E F : ScBanach} (T : ScOperator E F) {c : F 0} (hc : c ∈ F.smooth) {U : Set (E 0)}
  (hU : IsOpen U)

include hc hU

lemma p1bt_aff_smooth : IsScSmooth U fun v => T 0 v + c := by
  have hD := (relOpen_of_isOpen hU).isScDomain
  exact (T.isScSmooth hD).add hD (isScSmooth_const_of_mem_smooth hD hc)

lemma p1bt_aff_scDeriv {z : E 1} (hz : z ∈ E.lvlSet U 1) :
    scDeriv U (fun v => T 0 v + c) z = T 0 :=
  scDeriv_eq_of_hasFDerivAt (relOpen_of_isOpen hU) (p1bt_aff_smooth T hc hU).isSc1 hz
    ((T 0).hasFDerivAt.add_const c)

lemma p1bt_aff_levelDeriv {m : ℕ} {x : E (m + 1)} (hx : x ∈ E.lvlSet U (m + 1)) :
    levelDeriv (scDeriv U fun v => T 0 v + c) m x = T m := by
  have hD : scDeriv U (fun v => T 0 v + c) (E.shift.toBase m x) = T 0 :=
    p1bt_aff_scDeriv T hc hU (E.mem_lvlSet_shift_toBase.2 hx)
  have h : ∃ S : E m →L[ℝ] F m, ∀ v, F.toBase m (S v) =
      scDeriv U (fun v => T 0 v + c) (E.shift.toBase m x) (E.toBase m v) :=
    ⟨T m, fun v => by rw [hD, T.toBase_comm]⟩
  ext v
  apply F.toBase_injective m
  rw [toBase_levelDeriv h, hD, T.toBase_comm]

lemma p1bt_aff_derivOpAt (hf : IsScSmooth U fun v => T 0 v + c) {x : E 1}
    (hx : x ∈ E.lvlSet U 1) (hs : x ∈ E.smoothLvl 1) : derivOpAt hf hx hs = T :=
  ScOperator.ext_base (by rw [derivOpAt_zero, p1bt_aff_scDeriv T hc hU hx])

/-- **Proposition 4.7** for `v ↦ T v + c`, `T` regularizing, `c` smooth. -/
theorem p1bt_aff_prop_4_7 (hreg : T.IsRegularizing) : Prop_4_7 U fun v => T 0 v + c := by
  refine ⟨p1bt_aff_smooth T hc hU, fun m x _ hfx => hreg (m + 1) _ ?_⟩
  obtain ⟨y, hy⟩ := hfx
  obtain ⟨c', hc'⟩ := F.mem_smooth_iff.1 hc (m + 1)
  exact ⟨y - c', by rw [map_sub, hy, hc', add_sub_cancel_right]⟩

/-- **Proposition 4.23** for `v ↦ T v + c`, `T` sc-Fredholm, `A = 0`, `H = E`. -/
theorem p1bt_aff_prop_4_23 (hT : IsScFredholm T) :
    Prop_4_23 U (fun v => T 0 v + c) ⊥ ⊤ (p1bt_aff_smooth T hc hU) := by
  refine ⟨⟨fun x hx hs => ?_, fun x hx hs x' hx' hs' => ?_⟩,
    fun m => ⟨1, one_pos, fun a _ _ => ?_⟩, ?_⟩
  · rw [p1bt_aff_derivOpAt T hc hU]; exact hT
  · rw [p1bt_aff_derivOpAt T hc hU, p1bt_aff_derivOpAt T hc hU]
  · obtain ⟨cm, hcm⟩ := F.mem_smooth_iff.1 hc m
    have e : (fun η : E.levelSub ⊤ m => levelMap (fun v => T 0 v + c) m (a + η)) =
        fun η : E.levelSub ⊤ m => T m (a + η) + cm := funext fun η =>
      levelMap_eq_of_toBase_eq (by rw [map_add, T.toBase_comm, hcm])
    rw [e]
    exact (((T m).contDiff.comp (contDiff_const.add (E.levelSub ⊤ m).subtypeL.contDiff)).add
      contDiff_const).contDiffOn
  · intro K _ _ _ m p p₀ h y z hp _ _ _ hhb hD hy hz
    obtain ⟨s⟩ := hT
    have hD' : ∀ j, T m (h j) = y j + F.incl m (z j) := fun j => by
      rw [← p1bt_aff_levelDeriv T hc hU (hp j).2]; exact hD j
    obtain ⟨M, hM⟩ := hz
    obtain ⟨Kc, hKc, hsub⟩ :=
      (F.incl_isCompactOperator m).image_closedBall_subset_compact (f := (F.incl m).toLinearMap) M
    have hmem : ∀ j, F.incl m (z j) ∈ Kc := fun j =>
      hsub ⟨z j, by rw [Metric.mem_closedBall, dist_zero_right]; exact hM j, rfl⟩
    obtain ⟨c₀, -, φ, hφ, hlim⟩ := hKc.tendsto_subseq hmem
    have hc₀ : Tendsto (fun j => T m ((h ∘ φ) j)) atTop (𝓝 (0 + c₀)) := by
      simp only [Function.comp_apply, hD']
      exact (hy.comp hφ.tendsto_atTop).add hlim
    obtain ⟨Mh, hMh⟩ := hhb
    obtain ⟨h₀, ψ, hψ, hlim'⟩ :=
      exists_tendsto_subseq_of_isFredholm (s.isFredholm m) ⟨Mh, fun j => hMh (φ j)⟩ hc₀
    exact ⟨h₀, φ ∘ ψ, hφ.comp hψ, hlim'⟩

/-- **Proposition 4.25** for `v ↦ T v + c`: the derivative does not depend on the point. -/
theorem p1bt_aff_prop_4_25 (A H : Submodule ℝ (E 0)) : Prop_4_25 U (fun v => T 0 v + c) A H := by
  intro m lam hlam
  refine ⟨1, one_pos, fun a _ _ ha η _ _ haη h _ => ?_⟩
  rw [p1bt_aff_levelDeriv T hc hU ha, p1bt_aff_levelDeriv T hc hU haη, sub_self, norm_zero]
  positivity

end Affine

/-! ## 2. The projections of a splicing as a family of sc-operators -/

section Fam

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {X : ScBanach} (S : ScSplicing (ScBanach.const V) X univ)

/-- The map `π(a, η) = π_a η` on `V ⊕ X`. -/
abbrev p1btPi : ((ScBanach.const V).prod X) 0 → X 0 := fun p => S.proj p.1 p.2

lemma p1bt_lvl_mem {a : V} (ha : a ∈ S.V) (m : ℕ) (η : X m) :
    ((a, η) : ((ScBanach.const V).prod X) m) ∈
      ((ScBanach.const V).prod X).lvlSet (S.V ×ˢ univ) m := by
  rw [ScBanach.mem_lvlSet, ScBanach.prod_toBase, ScBanach.const_toBase]
  exact ⟨ha, mem_univ _⟩

lemma p1bt_toBase_lvl {a : V} (ha : a ∈ S.V) (m : ℕ) (η : X m) :
    X.toBase m (levelMap (p1btPi S) m ((a, η) : ((ScBanach.const V).prod X) m)) =
      S.proj a (X.toBase m η) := by
  rw [(S.isScSmooth 0).toBase_levelMap (p1bt_lvl_mem S ha m η), ScBanach.prod_toBase,
    ScBanach.const_toBase]

/-- `π_a` on level `m`, for `a ∈ V_S`. -/
def p1btLvl {a : V} (ha : a ∈ S.V) (m : ℕ) : X m →L[ℝ] X m where
  toFun η := levelMap (p1btPi S) m ((a, η) : ((ScBanach.const V).prod X) m)
  map_add' η η' := X.toBase_injective m (by
    rw [map_add, p1bt_toBase_lvl S ha, p1bt_toBase_lvl S ha, p1bt_toBase_lvl S ha, map_add,
      map_add])
  map_smul' t η := X.toBase_injective m (by
    rw [map_smul, p1bt_toBase_lvl S ha, p1bt_toBase_lvl S ha, map_smul, map_smul]; rfl)
  cont := ((S.isScSmooth 0).continuousOn m).comp_continuous
    (continuous_const.prodMk continuous_id) fun η => p1bt_lvl_mem S ha m η

lemma p1btLvl_toBase {a : V} (ha : a ∈ S.V) (m : ℕ) (η : X m) :
    X.toBase m (p1btLvl S ha m η) = S.proj a (X.toBase m η) := p1bt_toBase_lvl S ha m η

open scoped Classical in
/-- **`π_a` as an sc-operator** (the identity for `a ∉ V_S`). -/
def p1btOp (a : V) : ScOperator X X :=
  if ha : a ∈ S.V then
    { lvl := p1btLvl S ha
      incl_comm := fun m x => X.toBase_injective m (by
        change X.toBase (m + 1) (p1btLvl S ha (m + 1) x) =
          X.toBase m (p1btLvl S ha m (X.incl m x))
        rw [p1btLvl_toBase, p1btLvl_toBase]
        rfl) }
  else ScOperator.id X

lemma p1btOp_apply {a : V} (ha : a ∈ S.V) (η : X 0) : p1btOp S a 0 η = S.proj a η := by
  unfold p1btOp
  rw [dif_pos ha]
  exact levelMap_zero _ _

variable {ρ₁ : ℝ} (hSV : ∀ a, a ∈ S.V ↔ ‖a‖ < ρ₁) (hρ₁ : 0 < ρ₁) (hS0 : ∀ η, S.proj 0 η = η)

include hSV in
lemma p1bt_parU : parU V X ρ₁ = S.V ×ˢ (univ : Set (X 0)) := by
  ext p
  exact ⟨fun h => ⟨(hSV _).2 h, mem_univ _⟩, fun h => (hSV _).1 h.1⟩

/-- **The family `π_a` of a splicing** as a `P1FibFam`. -/
def p1btFam : P1FibFam V where
  X := X
  r := ρ₁
  r_pos := hρ₁
  P := p1btOp S
  smooth := by
    have hD : IsScDomain (parDom V X) (parU V X ρ₁) := isScDomain_parU
    rw [p1bt_parU S hSV] at hD ⊢
    exact S.isScSmooth.congr hD fun p hp => (p1btOp_apply S hp.1 p.2).symm
  idem a ha x := by
    have ha' := (hSV a).2 ha
    rw [p1btOp_apply S ha', p1btOp_apply S ha', S.proj_proj ha']
  zero x := by
    rw [p1btOp_apply S ((hSV 0).2 (by rw [norm_zero]; exact hρ₁)), hS0]

lemma p1btFam_apply {a : V} (ha : a ∈ S.V) (η : X 0) :
    (p1btFam S hSV hρ₁ hS0).P a 0 η = S.proj a η := p1btOp_apply S ha η

end Fam

/-! ## 3. The base retraction onto `O = K^S ∩ {‖η‖ < ρ}` -/

section Base

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {X : ScBanach} (S : ScSplicing (ScBanach.const V) X univ) (ρ : ℝ)

/-- The domain `{a ∈ V_S, ‖π_a η‖ < ρ}`. -/
def p1btU : Set ((parDom V X) 0) := {x | x.1 ∈ S.V ∧ ‖S.proj x.1 x.2‖ < ρ}

lemma p1btU_isOpen : IsOpen (p1btU S ρ) := by
  obtain ⟨_, O', hO', hV⟩ := S.relOpen
  rw [inter_univ] at hV
  have h1 : IsOpen (S.V ×ˢ (univ : Set (X 0))) := by rw [hV]; exact hO'.prod isOpen_univ
  have hc : ContinuousOn (fun p : (parDom V X) 0 => S.proj p.1 p.2) (S.V ×ˢ univ) :=
    S.isScSmooth.isSc1.isSc0.continuousOn_base
  have h := hc.isOpen_inter_preimage h1
    (isOpen_lt continuous_norm continuous_const : IsOpen {b : X 0 | ‖b‖ < ρ})
  convert h using 1
  ext x
  exact ⟨fun hx => ⟨⟨hx.1, mem_univ _⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩

/-- **The retraction** `(a, η) ↦ (a, π_a η)` of `{a ∈ V_S, ‖π_a η‖ < ρ}`. -/
def p1btR : ScRetraction (parDom V X) (univ ×ˢ univ) where
  U := p1btU S ρ
  toFun := S.retr
  relOpen := by rw [univ_prod_univ]; exact relOpen_of_isOpen (p1btU_isOpen S ρ)
  mapsTo x hx := by
    change x.1 ∈ S.V ∧ ‖S.proj x.1 (S.proj x.1 x.2)‖ < ρ
    rw [S.proj_proj hx.1]; exact hx
  isScSmooth := S.isScSmooth_retr.of_subset (relOpen_of_isOpen (p1btU_isOpen S ρ)).isScDomain
    fun x (hx : x ∈ p1btU S ρ) => (⟨hx.1, mem_univ _⟩ : x ∈ S.V ×ˢ (univ : Set (X 0)))
  idem x hx := Prod.ext rfl (S.proj_proj hx.1 x.2)

variable {S ρ} {O : Set ((parDom V X) 0)} (hO : ∀ x, x ∈ O ↔ x ∈ S.core ∧ ‖x.2‖ < ρ)
  {ρ₁ : ℝ} (hSV : ∀ a, a ∈ S.V ↔ ‖a‖ < ρ₁) (hρ₁ : 0 < ρ₁) (hS0 : ∀ η, S.proj 0 η = η)

/-- **The base retraction onto `O`** (`P1BgBase`), for the family `π_a`. -/
def p1btBase : P1BgBase O (p1btFam S hSV hρ₁ hS0) where
  r := p1btR S ρ
  retract_eq := by
    ext x
    rw [ScRetraction.mem_retract_iff, hO]
    constructor
    · rintro ⟨hU, hfix⟩
      have h2 : S.proj x.1 x.2 = x.2 := congrArg Prod.snd hfix
      refine ⟨⟨hU.1, h2⟩, ?_⟩
      have := hU.2
      rwa [h2] at this
    · rintro ⟨⟨hV, hp⟩, hn⟩
      exact ⟨⟨hV, by rw [hp]; exact hn⟩, Prod.ext rfl hp⟩
  isOpen := p1btU_isOpen S ρ
  fst _ _ := rfl
  rad x hx := (hSV _).1 hx.1

lemma p1btBase_r (x : (parDom V X) 0) :
    (p1btBase hO hSV hρ₁ hS0).r x = (x.1, S.proj x.1 x.2) := rfl

include hO in
lemma p1bt_mem_O {x : (parDom V X) 0} (hx : x ∈ O) : x.1 ∈ S.V ∧ S.proj x.1 x.2 = x.2 :=
  ((hO x).1 hx).1

include hO in
/-- The tautological section `g(a, η) = η` takes values in the fibres. -/
lemma p1bt_hgK : ∀ x ∈ O, (p1btFam S hSV hρ₁ hS0).P x.1 0 x.2 = x.2 := fun x hx => by
  rw [p1btFam_apply S hSV hρ₁ hS0 (p1bt_mem_O hO hx).1]; exact (p1bt_mem_O hO hx).2

end Base

/-! ## 4. The hypotheses `P1BgPoint` for the tautological section -/

section Point

variable {X : ScBanach} {S : ScSplicing (ScBanach.const ℂ) X univ} {ρ : ℝ}
  {O : Set ((parDom ℂ X) 0)} (hO : ∀ x, x ∈ O ↔ x ∈ S.core ∧ ‖x.2‖ < ρ)
  {ρ₁ : ℝ} (hSV : ∀ a, a ∈ S.V ↔ ‖a‖ < ρ₁) (hρ₁ : 0 < ρ₁) (hS0 : ∀ η, S.proj 0 η = η)

/-- `(b, w) ↦ (0, w)` on `ℂ ⊕ X`. -/
def p1btLV (X : ScBanach) : ScOperator (parDom ℂ X) (parDom ℂ X) where
  lvl _ := (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  incl_comm m _ := Prod.ext (by change (ScBanach.const ℂ).incl m 0 = 0; exact map_zero _) rfl

/-- `(b, w) ↦ (b, 0)` on `ℂ ⊕ X`. -/
def p1btLA (X : ScBanach) : ScOperator (parDom ℂ X) (parDom ℂ X) where
  lvl _ := (ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  incl_comm m _ := Prod.ext rfl (by change X.incl m 0 = 0; exact map_zero _)

lemma p1bt_snd_smooth {e : (parDom ℂ X) 0} (he : e ∈ (parDom ℂ X).smooth) : e.2 ∈ X.smooth := by
  refine X.mem_smooth_iff.2 fun m => ?_
  obtain ⟨y, hy⟩ := (parDom ℂ X).mem_smooth_iff.1 he m
  refine ⟨y.2, ?_⟩
  have := congrArg Prod.snd hy
  rwa [ScBanach.prod_toBase] at this

/-- `ℂ ⊕ X → X`, `(b, w) ↦ w`, is sc-Fredholm. -/
lemma p1bt_snd_fredholm (X : ScBanach) : IsScFredholm ((ScBanach.const ℂ).prodSndOp X) :=
  (isScFredholm_constProd (T := ScOperator.id X) (isScFredholm_id X) fun _ => rfl).1

lemma p1bt_snd_regularizing (X : ScBanach) : ((ScBanach.const ℂ).prodSndOp X).IsRegularizing := by
  rintro m x ⟨w, hw⟩
  refine ⟨((x.1 : ℂ), w), ?_⟩
  rw [ScBanach.prod_toBase, ScBanach.const_toBase]
  exact Prod.ext rfl hw

variable {e : (parDom ℂ X) 0} (heO : e ∈ O) (he : e ∈ (parDom ℂ X).smooth)

set_option hygiene false in
local notation "DD" => p1btBase hO hSV hρ₁ hS0
set_option hygiene false in
local notation "UE" => (fun v : (parDom ℂ X) 0 => v + e) ⁻¹' (p1btBase hO hSV hρ₁ hS0).r.U

include hO hSV hρ₁ hS0 heO he

/-- **`ker Dr_e(0) = 0 ⊕ ker π_{a₀}`**, and the linearization of the filled section on the line
`0 ⊕ X` is `(0, w) ↦ w − π_{a₀} w`. -/
theorem p1bt_derivs :
    (∀ h, scDeriv UE (fun v => (DD).r (v + e) - e) (0 : (parDom ℂ X) 1) (p1btLV X 0 h) =
      ((0 : ℂ), S.proj e.1 h.2)) ∧
    (∀ h, (scDeriv UE (fun v => (DD).r (v + e) - e) (0 : (parDom ℂ X) 1) h).1 = h.1) ∧
    (∀ h, scDeriv UE (fun v => (v + e).2 - p1btOp S (v + e).1 0 (v + e).2) (0 : (parDom ℂ X) 1)
      (p1btLV X 0 h) = h.2 - S.proj e.1 h.2) := by
  have heV : e.1 ∈ S.V := (p1bt_mem_O hO heO).1
  have heP : S.proj e.1 e.2 = e.2 := (p1bt_mem_O hO heO).2
  have hUeo : IsOpen UE := (DD).isOpen.preimage (continuous_id.add continuous_const)
  have hUeD : IsScDomain (parDom ℂ X) UE := (relOpen_of_isOpen hUeo).isScDomain
  have heU : e ∈ (DD).r.U := p1bg_mem_O_U (DD) heO
  have h0 : (0 : (parDom ℂ X) 0) ∈ UE := by
    change (0 : (parDom ℂ X) 0) + e ∈ (DD).r.U
    rw [zero_add]; exact heU
  have hx : (0 : (parDom ℂ X) 1) ∈ (parDom ℂ X).lvlSet UE 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  -- the line `0 ⊕ X` near `0`
  set U₁ : Set ((parDom ℂ X) 0) := (p1btLV X 0) ⁻¹' UE with hU₁
  have hU₁o : IsOpen U₁ := hUeo.preimage (p1btLV X 0).continuous
  have hU₁D : IsScDomain (parDom ℂ X) U₁ := (relOpen_of_isOpen hU₁o).isScDomain
  have h01 : (0 : (parDom ℂ X) 0) ∈ U₁ := by
    change p1btLV X 0 0 ∈ UE
    rw [map_zero]; exact h0
  have hx1 : (0 : (parDom ℂ X) 1) ∈ (parDom ℂ X).lvlSet U₁ 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h01
  have hLV1 : IsSc1 U₁ (p1btLV X 0) := ((p1btLV X).isScSmooth hU₁D).isSc1
  have hmaps : MapsTo (p1btLV X 0) U₁ UE := fun _ h => h
  have hrr : IsScSmooth UE fun v => (DD).r (v + e) - e :=
    IsScSmooth.comp hUeD (isScDomain_univ _) (isScSmooth_sub_const he (isScDomain_univ _))
      (IsScSmooth.comp hUeD (DD).r.isScDomain (DD).r.isScSmooth (isScSmooth_add_const he hUeD)
        fun _ hv => hv) (mapsTo_univ _ _)
  have hg : IsScSmooth (DD).r.U fun x : (parDom ℂ X) 0 => x.2 :=
    ((ScBanach.const ℂ).prodSndOp X).isScSmooth (DD).r.isScDomain
  have hkk : IsScSmooth UE fun v => (v + e).2 - p1btOp S (v + e).1 0 (v + e).2 :=
    IsScSmooth.comp hUeD (DD).r.isScDomain (p1bg_fill_smooth (D := DD) hg)
      (isScSmooth_add_const he hUeD) fun _ hv => hv
  -- the composites with `(b, w) ↦ (0, w)` are linear
  set LVP : (parDom ℂ X) 0 →L[ℝ] (parDom ℂ X) 0 :=
    (ContinuousLinearMap.inr ℝ _ _).comp ((S.proj e.1).comp (ContinuousLinearMap.snd ℝ _ _))
    with hLVP
  set LKP : (parDom ℂ X) 0 →L[ℝ] X 0 :=
    (ContinuousLinearMap.id ℝ (X 0) - S.proj e.1).comp (ContinuousLinearMap.snd ℝ _ _) with hLKP
  have F1 : (fun v => (DD).r (v + e) - e) ∘ p1btLV X 0 = LVP := by
    funext p
    refine Prod.ext ?_ ?_
    · change (0 : ℂ) + e.1 - e.1 = 0
      rw [zero_add, sub_self]
    · change S.proj ((0 : ℂ) + e.1) (p.2 + e.2) - e.2 = S.proj e.1 p.2
      rw [zero_add, map_add, heP, add_sub_cancel_right]
  have F2 : (fun v => (v + e).2 - p1btOp S (v + e).1 0 (v + e).2) ∘ p1btLV X 0 = LKP := by
    funext p
    change (p.2 + e.2) - p1btOp S ((0 : ℂ) + e.1) 0 (p.2 + e.2) = p.2 - S.proj e.1 p.2
    rw [zero_add, p1btOp_apply S heV, map_add, heP]
    abel
  have F3 : p1btLA X 0 ∘ (fun v => (DD).r (v + e) - e) = p1btLA X 0 := by
    funext v
    refine Prod.ext ?_ rfl
    change v.1 + e.1 - e.1 = v.1
    rw [add_sub_cancel_right]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have key := scDeriv_comp_apply' (relOpen_of_isOpen hU₁o) (relOpen_of_isOpen hUeo) hLV1
      hrr.isSc1 hmaps hx1 h
    rw [ScOperator.levelMap_eq, map_zero, (p1btLV X).scDeriv_eq hU₁D hx1, F1] at key
    have hc1 : IsSc1 U₁ LVP := by
      have := (theorem_1_3_1' hU₁D hUeD hLV1 hrr.isSc1 hmaps).1
      rwa [F1] at this
    rw [key, scDeriv_zero_eq_of_hasFDerivAt (relOpen_of_isOpen hU₁o) hc1 h01 LVP.hasFDerivAt]
    rfl
  · have key := scDeriv_comp_apply' (relOpen_of_isOpen hUeo)
      (relOpen_of_isOpen (E := parDom ℂ X) isOpen_univ) hrr.isSc1
      ((p1btLA X).isScSmooth (isScDomain_univ _)).isSc1 (mapsTo_univ _ _) hx h
    rw [(p1btLA X).scDeriv_eq (isScDomain_univ _) (mem_univ _), F3,
      (p1btLA X).scDeriv_eq hUeD hx] at key
    have k1 := congrArg Prod.fst key
    exact k1
  · have key := scDeriv_comp_apply' (relOpen_of_isOpen hU₁o) (relOpen_of_isOpen hUeo) hLV1
      hkk.isSc1 hmaps hx1 h
    rw [ScOperator.levelMap_eq, map_zero, (p1btLV X).scDeriv_eq hU₁D hx1, F2] at key
    have hc1 : IsSc1 U₁ LKP := by
      have := (theorem_1_3_1' hU₁D hUeD hLV1 hkk.isSc1 hmaps).1
      rwa [F2] at this
    rw [key, scDeriv_zero_eq_of_hasFDerivAt (relOpen_of_isOpen hU₁o) hc1 h01 LKP.hasFDerivAt]
    rfl

/-- **`ker Dr_e(0) = 0 ⊕ ker π_{a₀}`.** -/
theorem p1bt_Dr_eq_zero_iff (v : (parDom ℂ X) 0) :
    scDeriv UE (fun v => (DD).r (v + e) - e) (0 : (parDom ℂ X) 1) v = 0 ↔
      v.1 = 0 ∧ S.proj e.1 v.2 = 0 := by
  obtain ⟨D1, D2, -⟩ := p1bt_derivs hO hSV hρ₁ hS0 heO he
  constructor
  · intro hz
    have h1 := D2 v
    rw [hz] at h1
    have h1' : v.1 = 0 := h1.symm
    have ev : v = p1btLV X 0 v := Prod.ext (by rw [h1']; rfl) rfl
    rw [ev, D1] at hz
    exact ⟨h1', congrArg Prod.snd hz⟩
  · rintro ⟨h1, h2⟩
    have ev : v = p1btLV X 0 v := Prod.ext (by rw [h1]; rfl) rfl
    rw [ev, D1]
    exact Prod.ext rfl h2

/-- **The hypotheses `P1BgPoint` for the tautological section** `g(a, η) = η` at a smooth point
of `O`. -/
theorem p1bt_point : P1BgPoint (DD) (fun x : (parDom ℂ X) 0 => x.2) e := by
  have heV : e.1 ∈ S.V := (p1bt_mem_O hO heO).1
  obtain ⟨D1, D2, D3⟩ := p1bt_derivs hO hSV hρ₁ hS0 heO he
  have hUeo : IsOpen UE := (DD).isOpen.preimage (continuous_id.add continuous_const)
  have h0 : (0 : (parDom ℂ X) 0) ∈ UE := by
    change (0 : (parDom ℂ X) 0) + e ∈ (DD).r.U
    rw [zero_add]; exact p1bg_mem_O_U (DD) heO
  have hx : (0 : (parDom ℂ X) 1) ∈ (parDom ℂ X).lvlSet UE 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have hPe : ∀ k, p1btOp S e.1 0 k = S.proj e.1 k := p1btOp_apply S heV
  refine ⟨Eventually.of_forall fun y hy hP => ?_, ?_, ?_⟩
  · rw [p1btFam_apply S hSV hρ₁ hS0 hy.1] at hP
    exact Prod.ext rfl hP
  · -- the kernel isomorphism
    set Dr := scDeriv UE (fun v => (DD).r (v + e) - e) (0 : (parDom ℂ X) 1) with hDr
    set P := p1btOp S e.1 0 with hPdef
    set L := scDeriv UE (fun v => (v + e).2 - p1btOp S (v + e).1 0 (v + e).2)
      (0 : (parDom ℂ X) 1) with hL
    have hLv : ∀ v : (parDom ℂ X) 0, v.1 = 0 → L v = v.2 - S.proj e.1 v.2 := fun v h1 => by
      have ev : v = p1btLV X 0 v := Prod.ext (by rw [h1]; rfl) rfl
      rw [ev, hL, D3]
      rfl
    have hmem : ∀ v : LinearMap.ker (Dr : (parDom ℂ X) 0 →ₗ[ℝ] (parDom ℂ X) 0),
        L (v : (parDom ℂ X) 0) ∈ LinearMap.ker (P : X 0 →ₗ[ℝ] X 0) := fun v => by
      have hv := (p1bt_Dr_eq_zero_iff hO hSV hρ₁ hS0 heO he v).1 (LinearMap.mem_ker.1 v.2)
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hLv v hv.1, hPdef, hPe, hv.2,
        sub_zero, hv.2]
    set f := (L.comp (LinearMap.ker (Dr : (parDom ℂ X) 0 →ₗ[ℝ] (parDom ℂ X) 0)).subtypeL
      ).codRestrict (LinearMap.ker (P : X 0 →ₗ[ℝ] X 0)) hmem with hf
    have : CompleteSpace (LinearMap.ker (Dr : (parDom ℂ X) 0 →ₗ[ℝ] (parDom ℂ X) 0)) :=
      (ContinuousLinearMap.isClosed_ker Dr).completeSpace_coe
    have : CompleteSpace (LinearMap.ker (P : X 0 →ₗ[ℝ] X 0)) :=
      (ContinuousLinearMap.isClosed_ker P).completeSpace_coe
    have hinj : LinearMap.ker f.toLinearMap = ⊥ := by
      refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
      have hv' : L (v : (parDom ℂ X) 0) = 0 := congrArg Subtype.val hv
      have hvk := (p1bt_Dr_eq_zero_iff hO hSV hρ₁ hS0 heO he v).1 (LinearMap.mem_ker.1 v.2)
      rw [hLv v hvk.1, hvk.2, sub_zero] at hv'
      exact Subtype.ext (Prod.ext hvk.1 hv')
    have hsurj : LinearMap.range f.toLinearMap = ⊤ := by
      refine LinearMap.range_eq_top.2 fun ζ => ?_
      have hζ : S.proj e.1 (ζ : X 0) = 0 := by
        have h3 : p1btOp S e.1 0 (ζ : X 0) = 0 := LinearMap.mem_ker.1 ζ.2
        rwa [hPe] at h3
      have hv : Dr ((0 : ℂ), (ζ : X 0)) = 0 :=
        (p1bt_Dr_eq_zero_iff hO hSV hρ₁ hS0 heO he _).2 ⟨rfl, hζ⟩
      refine ⟨⟨((0 : ℂ), (ζ : X 0)), LinearMap.mem_ker.2 hv⟩, Subtype.ext ?_⟩
      change L ((0 : ℂ), (ζ : X 0)) = ζ
      rw [hLv _ rfl]
      change (ζ : X 0) - S.proj e.1 ζ = ζ
      rw [hζ, sub_zero]
    exact ⟨ContinuousLinearEquiv.ofBijective f hinj hsurj, fun v => rfl⟩
  · -- Propositions 4.7, 4.23, 4.25 for `v ↦ v₂ + e₂`
    have hc := p1bt_snd_smooth he
    have hTF := p1bt_snd_fredholm X
    have h47 := p1bt_aff_prop_4_7 ((ScBanach.const ℂ).prodSndOp X) hc hUeo
      (p1bt_snd_regularizing X)
    have h423 := p1bt_aff_prop_4_23 ((ScBanach.const ℂ).prodSndOp X) hc hUeo hTF
    have h425 := p1bt_aff_prop_4_25 ((ScBanach.const ℂ).prodSndOp X) hc hUeo ⊥ ⊤
    obtain ⟨s⟩ := hTF
    have hk : LinearMap.ker (scDeriv UE (fun v => ((ScBanach.const ℂ).prodSndOp X) 0 v + e.2)
        (0 : (parDom ℂ X) 1) : (parDom ℂ X) 0 →ₗ[ℝ] X 0) ≤ s.K := by
      rw [p1bt_aff_scDeriv _ hc hUeo hx, s.ker_eq]
    have := s.finite_K
    exact ⟨⊥, ⊤, h47, h423, h425, (parDom ℂ X).isScSplitting_bot_top, inferInstance, s.K, s.X,
      s.splitE, this, bot_le, le_top, hk⟩

end Point

section Final

variable {X : ScBanach} {S : ScSplicing (ScBanach.const ℂ) X univ} {ρ : ℝ}
  {O : Set ((parDom ℂ X) 0)} (hO : ∀ x, x ∈ O ↔ x ∈ S.core ∧ ‖x.2‖ < ρ)
  {ρ₁ : ℝ} (hSV : ∀ a, a ∈ S.V ↔ ‖a‖ < ρ₁) (hρ₁ : 0 < ρ₁) (hS0 : ∀ η, S.proj 0 η = η)

set_option hygiene false in
local notation "DD" => p1btBase hO hSV hρ₁ hS0

/-- **The tautological section is sc-Fredholm with tame germs**: the hypotheses of
`p1bg_isScFredholmSectionTame` are met. -/
theorem p1bt_isScFredholmSectionTame (hOr : IsScRetract (parDom ℂ X) (univ ×ˢ univ) O) (o₀ : O) :
    (p1bgBundle hOr o₀ (DD)).IsScFredholmSection (p1bgSec (p1bt_hgK hO hSV hρ₁ hS0)) ∧
      (p1bgBundle hOr o₀ (DD)).IsScFredholmSectionTame (p1bgSec (p1bt_hgK hO hSV hρ₁ hS0)) :=
  p1bg_isScFredholmSectionTame hOr o₀ (DD) (p1bt_hgK hO hSV hρ₁ hS0)
    (prop_4_7_scOperator ((ScBanach.const ℂ).prodSndOp X) (DD).isOpen (p1bt_snd_regularizing X))
    fun _ heO' he' => p1bt_point hO hSV hρ₁ hS0 heO' he'

end Final

end GWMemoir
