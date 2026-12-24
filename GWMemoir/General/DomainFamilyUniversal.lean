import GWMemoir.General.DomainFamilyUniversalMoving
import GWMemoir.General.DomainFamilyInnerDiscs
import GWMemoir.General.DomainFamilyProfile

/-!
# The universal property from the local universal property

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorem 2.19, pp. 26–28.

Let `ψ : β_{(b₀, k₀, σ₀)} → α_{o₀}` be an isomorphism.  The pairs with `(b₀)_x ≠ 0` are frozen: the surfaces
`β_{(b, k, σ)}` near `β_{(b₀, k₀, σ₀)}` are glued from the noded surface `Y = α_{o₀}` at the other pairs, with
structures and marked points which depend smoothly on `(b, k, σ)`.  Smaller discs avoid the marked points, a
diffeomorphism of `Y` keeps them fixed, and the plumbing constants are again those of gluing parameters.  Then the
local universal property at `o₀` gives the germ of Theorem 2.19.

## Main results

* `gluingStep_inner`, `gluingStep_fz`: smaller discs, and frozen pairs, as steps.
* `exists_const_mul`, `exists_gluingPar_const_mul`: the gluing parameters of the constants `c(b) λ`.
* `exists_isFamilyGermAt_frozen`: the germ from `β_{(b, k, σ)}` to the surfaces glued from `Y`.
* **`exists_germ_of_localUniversal`**: the germ of Theorem 2.19 at one isomorphism `ψ`.
* `isShort_exponential`; **`universalProperty_of_local`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure NodalSurface LocalFamily

/-! ## 1. The steps -/

/-- Composition of germs which are defined near `t₀` and near `s₀ = T(t₀)`. -/
theorem eventually_isFamilyGermAt_comp_at {L : Type} (A B C : SurfaceFamily L) {T : A.T → B.T} {T' : B.T → C.T}
    {f : ∀ t : A.T, A.𝒟.Glued (A.c t) → B.𝒟.Glued (B.c (T t))}
    {f' : ∀ t : B.T, B.𝒟.Glued (B.c t) → C.𝒟.Glued (C.c (T' t))} {t₀ : A.T} {s₀ : B.T} (e : T t₀ = s₀)
    (h' : ∀ᶠ t in 𝓝 s₀, IsFamilyGermAt B C T' f' t) (h : ∀ᶠ t in 𝓝 t₀, IsFamilyGermAt A B T f t) :
    ∀ᶠ t in 𝓝 t₀, IsFamilyGermAt A C (fun t => T' (T t)) (fun t ζ => f' (T t) (f t ζ)) t := by
  subst e; exact eventually_isFamilyGermAt_comp h' h

section Steps

variable {X Y : NodalSurface 0}

/-- Smaller discs. -/
theorem gluingStep_inner (𝒟 : SmallDiskStructure X) (l : SphereScale) {t : GluePar 𝒟} (h : IsShort l t.2) :
    GluingStep 𝒟 (inner 𝒟 l) (innerPar l) (fun t => t.1.1) (innerInv 𝒟 l) t where
  agrees := inner_agreesOn t.1.2
  iso := exists_innerIso_symm h t.1.2
  continuousAt := (continuous_subtype_val.comp continuous_fst).continuousAt
  smoothJ _ _ _ _ _ _ h1 _ := h1
  smoothPar := smoothPar_innerPar (c := fun c => c) ⟨id, contDiffAt_id, Eventually.of_forall fun _ => rfl⟩
    continuousAt_id h
  coreSmooth := coreSmoothAt_innerInv (c := fun c => c) (continuousAt_val _)
    ⟨id, contDiffAt_id, Eventually.of_forall fun _ => rfl⟩ continuousAt_id h

/-- Frozen pairs. -/
theorem gluingStep_fz (B : FrozenBase X Y) (T : TwistFamily B.𝒟 B.c₀) {t : GluePar B.𝒟} (h : t.2.1 ∈ T.V) :
    GluingStep B.𝒟 B.discs B.par (FrozenBase.K T) (FrozenBase.fz T) t where
  agrees := FrozenBase.K_agreesOn T h
  iso := FrozenBase.exists_iso_fz T h t.1.2
  continuousAt := FrozenBase.continuousAt_K T h
  smoothJ _ _ _ τ w₀ h0 h1 h2 := FrozenBase.smoothJ_K T (by rw [h0]; exact h) h1 h2
  smoothPar := ⟨fun w e => w (B.upEdge e), contDiffAt_pi.2 fun e => contDiffAt_apply (𝕜 := ℝ) (E := ℂ) _ _,
    Eventually.of_forall fun _ => rfl⟩
  coreSmooth := FrozenBase.coreSmoothAt_fz T h

/-- Small discs avoid finitely many points which are not nodal. -/
theorem exists_scale_notMem {I : Type} [Finite I] (𝒟 : SmallDiskStructure X) (s : I → X.S)
    (hs : ∀ i, s i ∉ nodalPts X) : ∃ l : SphereScale, ∀ i, s i ∉ (inner 𝒟 l).union := by
  have h1 : ∀ᶠ l : ℝ in atTop, ∀ (i : I) (x : nodalPts X), s i ∈ (𝒟.chart x).source → 1 < l * ‖𝒟.chart x (s i)‖ :=
    eventually_all.2 fun i => eventually_all.2 fun x => by
      by_cases h : s i ∈ (𝒟.chart x).source
      · have h2 : 0 < ‖𝒟.chart x (s i)‖ := norm_pos_iff.2 fun h2 => hs i (by
          rw [(𝒟.chart x).injOn h (𝒟.mem x) (h2.trans (𝒟.zero x).symm)]; exact x.2)
        filter_upwards [(tendsto_id.atTop_mul_const h2).eventually (eventually_gt_atTop 1)] with l hl _ using hl
      · exact Eventually.of_forall fun l h' => absurd h' h
  obtain ⟨l, h2, h3⟩ := ((eventually_ge_atTop (2 : ℝ)).and h1).exists
  refine ⟨⟨l, h2⟩, fun i hi => ?_⟩
  obtain ⟨x, hx⟩ := mem_union.1 hi
  rw [inner_cdisk le_rfl, mem_shrink_cdisk] at hx
  exact absurd hx.2 (not_le.2 (h3 i x hx.1))

end Steps

/-! ## 2. The gluing parameters -/

section Profile

/-- For small `a` the constant `c(a) λ`, `λ ≠ 0`, is the constant of a gluing parameter which depends smoothly on
`a`. -/
theorem exists_const_mul (κ : GluingProfile) {lam : ℂ} (hl : lam ≠ 0) : ∃ P : ℂ → ℂ, P 0 = 0 ∧
    ∀ᶠ a in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ P a ∧ κ.const (P a) = lam * κ.const a := by
  cases κ
  · refine ⟨fun a => mulPar (a, lam), mulPar_zero_left _, ?_⟩
    have h1 : ContinuousAt (fun a : ℂ => ‖gluingConst a * lam‖) 0 :=
      (contDiff_gluingConst.continuous.mul continuous_const).norm.continuousAt
    have h2 : ‖gluingConst 0 * lam‖ < 1 := by simp
    filter_upwards [h1.eventually (gt_mem_nhds h2)] with a ha
    exact ⟨ContDiffAt.comp a (g := mulPar) (contDiffAt_mulPar hl ha) (contDiffAt_id.prodMk contDiffAt_const),
      (gluingConst_mulPar hl ha).trans (mul_comm _ _)⟩
  · exact ⟨fun a => lam * a, mul_zero _, Eventually.of_forall fun a =>
      ⟨contDiffAt_const.mul contDiffAt_id, rfl⟩⟩

/-- The gluing parameters of a family of plumbing constants `λ c(b_{u(e)})`. -/
theorem exists_gluingPar_const_mul (κ : GluingProfile) {lam : ℂ} (hl : lam ≠ 0) {X₀ Y : NodalSurface 0}
    (u : Y.nodes → X₀.nodes) {C : GluingPar X₀ → PlumbingPar Y} {b₀ : GluingPar X₀} (h0 : ∀ e, b₀.1 (u e) = 0)
    (hC : ∀ᶠ b in 𝓝 b₀, ∀ e, (C b).1 e = lam * κ.const (b.1 (u e))) :
    ∃ β : GluingPar X₀ → GluingPar Y, β b₀ = 0 ∧ (∀ᶠ b in 𝓝 b₀, κ.par (β b) = C b) ∧
      ∀ᶠ b in 𝓝 b₀, SmoothGluingPar (Subtype.val : GluingPar X₀ → X₀.nodes → ℂ) β b := by
  classical
  obtain ⟨P, hP0, hP⟩ := exists_const_mul κ hl
  let A : (X₀.nodes → ℂ) → Y.nodes → ℂ := fun w e => P (w (u e))
  have hA0 : A b₀.1 = 0 := funext fun e => by change P (b₀.1 (u e)) = 0; rw [h0, hP0]
  have hc : ∀ e, Tendsto (fun b : GluingPar X₀ => b.1 (u e)) (𝓝 b₀) (𝓝 0) := fun e => by
    have h1 : Continuous fun b : GluingPar X₀ => b.1 (u e) := (continuous_apply (u e)).comp continuous_subtype_val
    have h2 := h1.tendsto b₀
    rwa [h0] at h2
  have h1 : ∀ᶠ b in 𝓝 b₀, ∀ e, ContDiffAt ℝ ∞ P (b.1 (u e)) ∧ κ.const (P (b.1 (u e))) = lam * κ.const (b.1 (u e)) :=
    eventually_all.2 fun e => (hc e).eventually hP
  have h2 : ∀ᶠ b in 𝓝 b₀, ∀ e, ‖A b.1 e‖ < 1 / 2 := eventually_all.2 fun e => by
    have h3 : ContinuousAt P 0 := hP.self_of_nhds.1.continuousAt
    have h4 := (h3.tendsto.comp (hc e)).norm
    rw [hP0, norm_zero] at h4
    exact h4.eventually (gt_mem_nhds (by norm_num))
  let β : GluingPar X₀ → GluingPar Y := fun b => if h : ∀ e, ‖A b.1 e‖ < 1 / 2 then ⟨A b.1, h⟩ else 0
  have hβ : ∀ᶠ b in 𝓝 b₀, (β b).1 = A b.1 := by
    filter_upwards [h2] with b hb
    exact congrArg Subtype.val (dif_pos hb : β b = ⟨A b.1, hb⟩)
  refine ⟨β, Subtype.ext (hβ.self_of_nhds.trans hA0), ?_, ?_⟩
  · filter_upwards [hβ, h1, hC] with b a1 a2 a3
    refine Subtype.ext (funext fun e => ?_)
    rw [GluingProfile.par_val, a1, a3]
    exact (a2 e).2
  · filter_upwards [hβ.eventually_nhds, h1] with b a1 a2
    refine ⟨A, contDiffAt_pi.2 fun e => ?_, a1⟩
    exact ContDiffAt.comp (g := P) (f := fun w : X₀.nodes → ℂ => w (u e)) b.1 (a2 e).1
      (contDiffAt_apply (𝕜 := ℝ) (E := ℂ) _ _)

lemma const_eq_zero_iff (κ : GluingProfile) (a : ℂ) : κ.const a = 0 ↔ a = 0 := by
  cases κ
  · exact gluingConst_eq_zero_iff
  · exact Iff.rfl

lemma smoothConst_par (κ : GluingProfile) {X₀ : NodalSurface 0} (b : GluingPar X₀) : SmoothConst κ.par b :=
  SmoothGluingPar.par (a := fun b => b) ⟨id, contDiffAt_id, Eventually.of_forall fun _ => rfl⟩ κ

end Profile

/-! ## 3. The surfaces glued from `Y` -/

section Main

variable {L : Type} {κ : GluingProfile} {X' : NodalSurface 0} {𝒟' : SmallDiskStructure X'} {I : Type} {ℓ : I → L}

/-- **The frozen germ.**  For an isomorphism `ψ : β_{t₀} → β`, `β = (Y, P)`, and `t₀ = (b₀, k₀, σ₀)`, there are a small
disk structure `𝒟` of `Y` whose discs do not contain the marked points, and a germ of isomorphisms from the surfaces
`β_{(b, k, σ)}` to the surfaces glued from `Y` with `𝒟`, with constants `λ c(b_{u(e)})`, given at `t₀` by `ψ`. -/
theorem exists_isFamilyGermAt_frozen [Finite I] {t₀ : DomainPar 𝒟' I} (hg : GoodPoints κ t₀)
    (hs : IsShort twoScale (κ.par t₀.1)) {β : MarkedSurface L} (ψ : MarkedSurface.Iso (domSurf κ ℓ t₀) β) :
    ∃ (𝒟 : SmallDiskStructure β.X) (C : GluingPar X' → PlumbingPar β.X) (u : β.X.nodes → X'.nodes) (lam : ℂ)
      (T : DomainPar 𝒟' I → RawPar 𝒟 X' I) (f : ∀ t : DomainPar 𝒟' I, 𝒟'.Glued (κ.par t.1) → 𝒟.Glued (C (T t).1.2)),
      (∀ i, ψ.φ (𝒟'.proj (κ.par t₀.1) (t₀.2.2 i)) ∉ 𝒟.union) ∧ lam ≠ 0 ∧ (∀ e, t₀.1.1 (u e) = 0) ∧
      (∀ᶠ b in 𝓝 t₀.1, ∀ e, (C b).1 e = lam * κ.const (b.1 (u e))) ∧
      T t₀ = ((⟨β.X.j, fun _ _ _ => rfl⟩, t₀.1), fun i => ψ.φ (𝒟'.proj (κ.par t₀.1) (t₀.2.2 i))) ∧
      (∀ ζ, f t₀ ζ = 𝒟.proj (C (T t₀).1.2) (ψ.φ ζ)) ∧
      ∀ᶠ t in 𝓝 t₀, IsFamilyGermAt (domFamily κ 𝒟' ℓ) (rawFamily 𝒟 C ℓ) T f t := by
  obtain ⟨b₀, k₀, σ₀⟩ := t₀
  change IsShort twoScale (κ.par b₀) at hs
  have hd : ∀ i, σ₀ i ∈ 𝒟'.dom (κ.par b₀) := hg.mem_dom
  have hn : ∀ i, σ₀ i ∉ nodalPts X' := hg.not_nodal
  let B : FrozenBase X' β.X := FrozenBase.ofIso twoScale hs k₀.2 ψ.1
  let W : TwistFamily B.𝒟 B.c₀ := (exists_twistFamily _ _).some
  have hBq : ∀ {p}, p ∈ B.𝒟.dom B.c₀ → B.q p = ψ.φ (𝒟'.proj (κ.par b₀) p) := fun hp =>
    FrozenBase.ofIso_q hs k₀.2 ψ.1 hp
  let s : I → β.X.S := fun i => ψ.φ (𝒟'.proj (κ.par b₀) (σ₀ i))
  have hsn : ∀ i, s i ∉ nodalPts β.X := fun i h => by
    have h1 := (nodalMap ψ.1.symm ⟨s i, h⟩).2
    rw [nodalMap_coe] at h1
    have h2 : ψ.1.symm.φ (s i) = 𝒟'.proj (κ.par b₀) (σ₀ i) := ψ.1.symm_apply_apply _
    have h1' : 𝒟'.proj (κ.par b₀) (σ₀ i) ∈ nodalPts (𝒟'.glueC (κ.par b₀) k₀.1 k₀.2) := h2 ▸ h1
    obtain ⟨y, h0, hy⟩ := (SmallDiskStructure.mem_nodalPts_glueC k₀.2).1 h1'
    exact hn i ((SmallDiskStructure.proj_nodal_eq_iff h0 (hd i)).1 hy ▸ y.2)
  obtain ⟨l, hl⟩ := exists_scale_notMem B.discs s hsn
  -- lifts for the smaller discs
  have hlift : ∀ ζ : 𝒟'.Glued (κ.par b₀), ∃ p ∈ B.𝒟.dom B.c₀, 𝒟'.proj (κ.par b₀) p = ζ := fun ζ => by
    obtain ⟨p, hp, h⟩ := GluingRel.exists_rep (G := B.𝒟.plumb B.c₀) (innerInv 𝒟' twoScale (κ.par b₀) ζ)
    refine ⟨p, hp, ?_⟩
    rw [← innerMap_proj hs hp]
    exact (congrArg (innerMap 𝒟' twoScale (κ.par b₀)) h).trans (innerMap_inv hs ζ)
  choose q hq hqs using fun i => hlift (𝒟'.proj (κ.par b₀) (σ₀ i))
  have hqn : ∀ i, q i ∉ nodalPts X' := fun i h => by
    have h0 : (κ.par b₀).at' ⟨q i, h⟩ = 0 :=
      (SmallDiskStructure.nodal_mem_dom_iff (𝒟 := 𝒟') ⟨q i, h⟩).1 (inner_dom_subset hs (hq i))
    exact hn i ((SmallDiskStructure.proj_nodal_eq_iff (y := ⟨q i, h⟩) h0 (hd i)).1 (hqs i) ▸ h)
  -- first step: smaller discs
  obtain ⟨G₁, hG₁, g₁⟩ := exists_isFamilyGermAt_of_step (𝒟 := 𝒟') (C := κ.par) ℓ (t₀ := ((k₀, b₀), σ₀))
    (Eventually.of_forall (smoothConst_par κ))
    ((continuousAt_snd (p := ((k₀, κ.par b₀) : GluePar 𝒟'))).eventually (isOpen_isShort.mem_nhds hs) |>.mono
      fun t ht => gluingStep_inner 𝒟' twoScale ht) hd hn hq
    (fun i => (innerInv_proj hs (hq i)).symm.trans (congrArg _ (hqs i)))
  have e₁ : stepPar (inner 𝒟' twoScale) (fun t => t.1.1) κ.par G₁ ((k₀, b₀), σ₀) =
      ((⟨k₀.1, inner_agreesOn k₀.2⟩, b₀), q) :=
    Prod.ext (Prod.ext (stepPar_k (C := κ.par) G₁ (t := ((k₀, b₀), σ₀)) (inner_agreesOn k₀.2)) rfl) (funext hG₁)
  -- second step: frozen pairs
  let C₁ : GluingPar X' → PlumbingPar X' := fun b => innerPar twoScale (κ.par b)
  have hC₁ : ∀ᶠ b in 𝓝 b₀, SmoothConst C₁ b := by
    filter_upwards [κ.continuous_par.continuousAt.eventually (isOpen_isShort.mem_nhds hs)] with b hb
    exact (smoothConst_par κ b).comp (gluingStep_inner 𝒟' twoScale (t := (k₀, κ.par b)) hb).smoothPar
  have hV : ∀ᶠ t in 𝓝 ((⟨k₀.1, inner_agreesOn k₀.2⟩, C₁ b₀) : GluePar B.𝒟), t.2.1 ∈ W.V :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.eventually (W.isOpen.mem_nhds W.mem)
  have hpar0 : ∀ y, (B.par B.c₀).at' y = 0 := fun y => (B.par_at B.c₀ y).trans (B.up_eq_zero y)
  have hdom0 : ∀ y, y ∈ B.discs.dom (B.par B.c₀) := fun y x hx => absurd (hpar0 x) hx
  obtain ⟨G₂, hG₂, g₂⟩ := exists_isFamilyGermAt_of_step (𝒟 := B.𝒟) (C := C₁) ℓ
    (t₀ := ((⟨k₀.1, inner_agreesOn k₀.2⟩, b₀), q)) (q₀ := s) hC₁ (hV.mono fun t ht => gluingStep_fz B W ht)
    hq hqn (fun i => hdom0 _) (fun i => by
      refine ((FrozenBase.fz_base W (hq i)).trans (congrArg _ ?_)).symm
      rw [hBq (hq i), hqs])
  have hK0 : FrozenBase.K W ((⟨k₀.1, inner_agreesOn k₀.2⟩, C₁ b₀) : GluePar B.𝒟) = β.X.j := FrozenBase.K_base W
  have e₂ : stepPar B.discs (FrozenBase.K W) C₁ G₂ ((⟨k₀.1, inner_agreesOn k₀.2⟩, b₀), q) =
      ((⟨β.X.j, fun _ _ _ => rfl⟩, b₀), s) := by
    refine Prod.ext (Prod.ext ?_ rfl) (funext hG₂)
    exact (stepPar_k (C := C₁) G₂ (t := ((⟨k₀.1, inner_agreesOn k₀.2⟩, b₀), q))
      (FrozenBase.K_agreesOn W W.mem)).trans (Subtype.ext hK0)
  -- third step: smaller discs which avoid the marked points
  let C₂ : GluingPar X' → PlumbingPar β.X := fun b => B.par (C₁ b)
  have hC₂ : ∀ᶠ b in 𝓝 b₀, SmoothConst C₂ b := by
    filter_upwards [hC₁] with b hb
    exact hb.comp ⟨fun w e => w (B.upEdge e), contDiffAt_pi.2 fun e => contDiffAt_apply (𝕜 := ℝ) (E := ℂ) _ _,
      Eventually.of_forall fun _ => rfl⟩
  have hsh : IsShort l (C₂ b₀) := fun y => by
    have := hpar0 y
    change l.1 ^ 2 * ‖(B.par B.c₀).at' y‖ < 1
    rw [this]; simp
  have hdom1 : ∀ y, y ∈ (inner B.discs l).dom (innerPar l (C₂ b₀)) := fun y x hx =>
    absurd ((innerPar_eq_zero_iff hsh x).2 (hpar0 x)) hx
  obtain ⟨G₃, hG₃, g₃⟩ := exists_isFamilyGermAt_of_step (𝒟 := B.discs) (C := C₂) ℓ
    (t₀ := ((⟨β.X.j, fun _ _ _ => rfl⟩, b₀), s)) (q₀ := s) hC₂
    ((continuousAt_snd (p := ((⟨β.X.j, fun _ _ _ => rfl⟩, C₂ b₀) : GluePar B.discs))).eventually
      (isOpen_isShort.mem_nhds hsh) |>.mono fun t ht => gluingStep_inner B.discs l ht) (fun i => hdom0 _) hsn
    (fun i => hdom1 _) (fun i => (innerInv_proj hsh (hdom1 _)).symm)
  have e₃ : stepPar (inner B.discs l) (fun t => t.1.1) C₂ G₃ ((⟨β.X.j, fun _ _ _ => rfl⟩, b₀), s) =
      ((⟨β.X.j, fun _ _ _ => rfl⟩, b₀), s) :=
    Prod.ext (Prod.ext (stepPar_k (C := C₂) G₃ (t := ((⟨β.X.j, fun _ _ _ => rfl⟩, b₀), s))
      (inner_agreesOn fun _ _ _ => rfl)) rfl) (funext hG₃)
  -- the composition
  have g₀ : ∀ᶠ t in 𝓝 ((b₀, k₀, σ₀) : DomainPar 𝒟' I),
      IsFamilyGermAt (domFamily κ 𝒟' ℓ) (rawFamily 𝒟' κ.par ℓ) toRaw (fun _ ζ => ζ) t :=
    Eventually.of_forall (isFamilyGermAt_toRaw κ ℓ)
  have c₁ := eventually_isFamilyGermAt_comp_at (domFamily κ 𝒟' ℓ) (rawFamily 𝒟' κ.par ℓ)
    (rawFamily (inner 𝒟' twoScale) C₁ ℓ) (t₀ := ((b₀, k₀, σ₀) : DomainPar 𝒟' I)) rfl g₁ g₀
  have c₂ := eventually_isFamilyGermAt_comp_at (domFamily κ 𝒟' ℓ) (rawFamily (inner 𝒟' twoScale) C₁ ℓ)
    (rawFamily B.discs C₂ ℓ) (t₀ := ((b₀, k₀, σ₀) : DomainPar 𝒟' I)) e₁ g₂ c₁
  have e₂' : stepPar B.discs (FrozenBase.K W) C₁ G₂
      (stepPar (inner 𝒟' twoScale) (fun t => t.1.1) κ.par G₁ ((k₀, b₀), σ₀)) =
        ((⟨β.X.j, fun _ _ _ => rfl⟩, b₀), s) := (congrArg _ e₁).trans e₂
  have c₃ := eventually_isFamilyGermAt_comp_at (domFamily κ 𝒟' ℓ) (rawFamily B.discs C₂ ℓ)
    (rawFamily (inner B.discs l) (fun b => innerPar l (C₂ b)) ℓ) (t₀ := ((b₀, k₀, σ₀) : DomainPar 𝒟' I)) e₂' g₃ c₂
  refine ⟨inner B.discs l, fun b => innerPar l (C₂ b), B.upEdge, (l.1 : ℂ) ^ 2 * (twoScale.1 : ℂ) ^ 2, _, _, hl,
    mul_ne_zero (pow_ne_zero 2 l.ne_zero) (pow_ne_zero 2 twoScale.ne_zero), fun e => ?_, ?_,
    (congrArg _ e₂').trans e₃, fun ζ => ?_, c₃⟩
  · obtain ⟨y, hy⟩ := exists_nodeOf e
    have h1 : (B.par B.c₀).1 e = 0 := by rw [← hy]; exact hpar0 y
    have h2 : (innerPar twoScale (κ.par b₀)).1 (B.upEdge e) = 0 := h1
    rw [innerPar_val hs, mul_eq_zero, or_iff_right (pow_ne_zero 2 twoScale.ne_zero), GluingProfile.par_val,
      const_eq_zero_iff] at h2
    exact h2
  · filter_upwards [κ.continuous_par.continuousAt.eventually (isOpen_isShort.mem_nhds hs),
      hC₂.self_of_nhds.continuousAt.eventually (isOpen_isShort.mem_nhds hsh)] with b h1 h2 e
    rw [innerPar_val h2]
    change _ * (innerPar twoScale (κ.par b)).1 (B.upEdge e) = _
    rw [innerPar_val h1, GluingProfile.par_val, mul_assoc]
  · obtain ⟨p, hp, rfl⟩ := hlift ζ
    change innerInv B.discs l (C₂ b₀) (FrozenBase.fz W B.c₀ (innerInv 𝒟' twoScale (κ.par b₀) _)) = _
    have h1 : innerInv 𝒟' twoScale (κ.par b₀) (𝒟'.proj (κ.par b₀) p) = B.𝒟.proj B.c₀ p := innerInv_proj hs hp
    rw [h1, FrozenBase.fz_base W hp, hBq hp]
    exact innerInv_proj hsh (hdom1 _)

/-! ## 4. The germ of Theorem 2.19 -/

variable {α : MarkedSurface L} {F : LocalFamily α}

/-- **The germ of Theorem 2.19** at an isomorphism `ψ : β_{t₀} → α_{o₀}`, from the local universal property at `o₀`.
The constants of `t₀` are assumed to be smaller than `1/4`; this holds always for the exponential profile. -/
theorem exists_germ_of_localUniversal [Finite I] {o₀ : F.O} (hL : LocalUniversal κ F o₀) {t₀ : DomainPar 𝒟' I}
    (hg : GoodPoints κ t₀) (hs : IsShort twoScale (κ.par t₀.1)) (ψ : MarkedSurface.Iso (domSurf κ ℓ t₀) (F.surf κ o₀)) :
    ∃ (μ : DomainPar 𝒟' I → F.O) (f : ∀ t : DomainPar 𝒟' I, 𝒟'.Glued (κ.par t.1) → F.𝒟.Glued (F.c κ (μ t))),
      μ t₀ = o₀ ∧
      (∀ ζ, ∀ q ∈ F.𝒟.dom (F.c κ o₀), ψ.φ ζ = F.𝒟.proj (F.c κ o₀) q →
        f t₀ ζ = F.𝒟.proj (F.c κ (μ t₀)) q) ∧
      ∀ᶠ t in 𝓝 t₀, IsSmoothGermAt κ ℓ F μ f t := by
  obtain ⟨𝒟, C, u, lam, T, f, hoff, hlam, hu, hC, hT0, hf0, hT⟩ := exists_isFamilyGermAt_frozen hg hs ψ
  obtain ⟨β, hβ0, hβ, hβs⟩ := exists_gluingPar_const_mul κ hlam u hu hC
  let s : I → (F.surf κ o₀).X.S := fun i => ψ.φ (𝒟'.proj (κ.par t₀.1) (t₀.2.2 i))
  have hsi : Injective s := fun i i' h => hg.injective (ψ.φ.injective h)
  have hP : ∀ l, (F.surf κ o₀).P l = s '' {i | ℓ i = l} := fun l => by
    rw [← ψ.2 l]
    change ψ.φ '' (𝒟'.proj (κ.par t₀.1) '' (t₀.2.2 '' {i | ℓ i = l})) = _
    exact ((image_image _ _ _).trans (image_image _ _ _)).trans rfl
  have hdisj : Disjoint 𝒟.union (F.surf κ o₀).marks := disjoint_right.2 fun p hp => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hp
    rw [hP] at hl
    obtain ⟨i, -, rfl⟩ := hl
    exact hoff i
  obtain ⟨T', f', hT'0, hf'0, hT'⟩ := exists_isFamilyGermAt_marked (κ := κ) (𝒟 := 𝒟) (C := C) ℓ hsi hoff hP hβ hβs
  obtain ⟨μ, g, hμ0, hg0, hμ⟩ := hL 𝒟 hdisj
  have hbase : T' ((⟨(F.surf κ o₀).X.j, fun _ _ _ => rfl⟩, t₀.1), s) = localBase 𝒟 := hT'0.trans (by rw [hβ0]; rfl)
  have c₁ := eventually_isFamilyGermAt_comp_at (domFamily κ 𝒟' ℓ) (rawFamily 𝒟 C ℓ)
    (markedFamily κ (F.surf κ o₀) 𝒟) hT0 hT' hT
  have hbase' : T' (T t₀) = localBase 𝒟 := (congrArg T' hT0).trans hbase
  have c₂ := eventually_isFamilyGermAt_comp_at (domFamily κ 𝒟' ℓ) (markedFamily κ (F.surf κ o₀) 𝒟)
    (memberFamily κ F) hbase' (hμ.mono fun t ht => ht.isFamilyGermAt) c₁
  refine ⟨fun t => μ (T' (T t)), fun t ζ => g (T' (T t)) (f' (T t) (f t ζ)), (congrArg μ hbase').trans hμ0,
    fun ζ q hq hψ => ?_, c₂.mono fun t ht => ht.isSmoothGermAt⟩
  have key₁ : ∀ t, t = (((⟨(F.surf κ o₀).X.j, fun _ _ _ => rfl⟩, t₀.1), s) : RawPar 𝒟 X' I) →
      ∀ y, f' t (𝒟.proj (C t.1.2) y) = 𝒟.proj (κ.par (T' t).2) y := by
    rintro _ rfl y
    refine hf'0 y fun x hx => absurd ?_ hx
    have h1 := hC.self_of_nhds (nodeOf x)
    rw [hu, (const_eq_zero_iff κ 0).2 rfl, mul_zero] at h1
    exact h1
  have key₂ : ∀ t, t = localBase 𝒟 → g t (𝒟.proj (κ.par t.2) (F.𝒟.proj (F.c κ o₀) q)) = F.𝒟.proj (F.c κ (μ t)) q := by
    rintro _ rfl; exact hg0 q hq
  change g (T' (T t₀)) (f' (T t₀) (f t₀ ζ)) = _
  have h1 : f t₀ ζ = 𝒟.proj (C (T t₀).1.2) (F.𝒟.proj (F.c κ o₀) q) := (hf0 ζ).trans (congrArg _ hψ)
  exact (congrArg (fun y => g (T' (T t₀)) (f' (T t₀) y)) h1).trans
    ((congrArg (g (T' (T t₀))) (key₁ _ hT0 _)).trans (key₂ _ hbase'))

/-- For the exponential profile the constants are always smaller than `1/4`. -/
theorem isShort_exponential {m : ℕ} {X : NodalSurface m} (b : GluingPar X) :
    IsShort twoScale (GluingProfile.exponential.par b) := fun x => by
  have h0 : (GluingProfile.exponential.par b).at' x = gluingConst (b.1 (nodeOf x)) := rfl
  rw [h0]
  by_cases h : b.1 (nodeOf x) = 0
  · rw [h]; simp
  have hr := norm_pos_iff.2 h
  have h1 : 2 < ‖b.1 (nodeOf x)‖⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hr]; linarith [b.2 (nodeOf x)]
  have h2 : 1 ≤ Neck.glLength (b.1 (nodeOf x)) := by
    rw [Neck.glLength, Neck.expProfile]
    have h3 : Real.exp 1 + 1 ≤ Real.exp 2 := by
      have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    linarith [Real.exp_lt_exp.2 h1]
  have h3 : ‖gluingConst (b.1 (nodeOf x))‖ < 1 / 4 := by
    rw [norm_gluingConst h]
    have h5 : Real.exp (-2) < 1 / 4 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_one_gt_d9]
    refine lt_of_le_of_lt (Real.exp_le_exp.2 ?_) h5
    nlinarith [Real.pi_gt_three]
  change (2 : ℝ) ^ 2 * _ < 1
  linarith

/-- **The universal property from the local universal property**, for the exponential profile. -/
theorem universalProperty_of_local (hL : ∀ o, LocalUniversal .exponential F o) :
    UniversalProperty .exponential F := fun _ _ _ _ _ t₀ hg o₀ ψ =>
  exists_germ_of_localUniversal (hL o₀) hg (isShort_exponential t₀.1) ψ

end Main

end GWMemoir.General
