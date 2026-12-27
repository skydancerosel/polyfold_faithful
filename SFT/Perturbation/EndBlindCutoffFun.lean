import SFT.Perturbation.EndBlindCutoffChart
import SFT.Perturbation.EndBlindIndependent
import SFT.Perturbation.DiscFieldChart

/-!
# Invariant functions on a chart which do not see the ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10 and §18.1; HWZ, *Polyfold and Fredholm Theory*, §5.5 and §12.3.

Let `X` be a chart of the space of buildings with the group `G`.  We construct sc-smooth, `G`-invariant functions `f_i ≥ 0` on `O` with `f_i = 0` at the centre, which do not depend on the maps near the free punctures,
and whose only common zero is the centre.  So the sets `{f_{i₁} < ε, …, f_{i_k} < ε}` are neighbourhoods of the centre for a topology which does not see the ends.  They are not small in the topology of `O`.

The functions are of the form `F((r, e^{-2πiϑ}, (ã, v)), ũ)`, where `F` satisfies `LevelSmoothOn` for a finite set of points of the core.

* `extPar`: the parameters `(r, e^{-2πiϑ}, (ã, v))`; `HasExtForm`: the local form of a function; `HasExtForm.comp_smooth`, `HasExtForm.act`.
* `ChartFn`: sc-smooth functions which do not see the ends and have this local form; `ChartFn.act`.
* **`exists_chartFns`**: the functions `f_i`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Perturbation

attribute [local instance] marksFintype

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

/-! ## 1. The parameters -/

/-- The space of the parameters `(r, e^{-2πiϑ}, (ã, v))`. -/
abbrev ExtPar (X : ChartData δ) : Type := (Fin X.B.top → ℝ) × ((IfacePair X.B → ℂ) × ParOf X)

variable {X : ChartData δ}

/-- **The parameters `(r, e^{-2πiϑ}, (ã(p), v))`** of `p`: the domain of the building, with the angles, and the parameters `r`. -/
def extPar (p : X.Sp 0) : ExtPar X := (p.1.1, fun z => dirOf z p, X.𝓕.famPar p)

/-- The parameters and the maps form families of class `C^{m+1}` on the level `m`. -/
theorem isFam_extPar (m : ℕ) {K : Set X.Srf.S} (hK : ∀ x ∈ K, x ∉ X.B.punct ∪ X.Srf.nodalPts) {p : X.Sp m} (hp : (X.Sp.toBase m p).1 ∈ glueOpen X.hB) :
    IsFam K (m + 1) (fun p : X.Sp m => extPar (X.Sp.toBase m p)) (fun p => uOf (X.Sp.toBase m p)) p := by
  have h1 := isFam_chart X.𝓕 X.L m hK hp
  refine ⟨?_, h1.map⟩
  let _ := X.hB.fintypeFree
  obtain ⟨R, A, V, hV⟩ := exists_gsp_parts X.N X.hB m
  obtain ⟨V', U, D, h⟩ := X.𝓕.exists_psp_parts X.N X.hB m
  have e1 : ∀ p : X.Sp m, (X.Sp.toBase m p).1.1 = R (U p) := fun p => by rw [(h p).2.1, hV (U p)]
  have e2 : ContDiff ℝ ∞ fun v : (ZSp δ X.hB X.N) m => ZSp.par ((ZSp δ X.hB X.N).toBase m v) := by
    obtain ⟨T, hT⟩ : ∃ T : (ZSp δ X.hB X.N) m →L[ℝ] NPar X.B, ∀ v, ZSp.par ((ZSp δ X.hB X.N).toBase m v) = T v :=
      ⟨ContinuousLinearMap.fst ℝ _ _, fun v => by
        have h1 := ScBanach.prod_toBase (ScBanach.const (NPar X.B)) ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (by norm_num)) m v
        rw [ScBanach.const_toBase] at h1
        exact congrArg Prod.fst h1⟩
    rw [funext hT]; exact T.contDiff
  have e3 : ∀ z, ContDiff ℝ ∞ fun p : X.Sp m => dirOf z (X.Sp.toBase m p) := fun z => by
    have e4 : (fun p : X.Sp m => dirOf z (X.Sp.toBase m p)) = fun p => Complex.exp (-2 * Real.pi * ((ZSp.par ((ZSp δ X.hB X.N).toBase m (V' p))).1 z).2.2.2 * Complex.I) := funext fun p => by rw [dirOf, (h p).1]
    rw [e4]
    have e5 := e2.comp V'.contDiff
    have e6 : ContDiff ℝ ∞ fun p : X.Sp m => ((ZSp.par ((ZSp δ X.hB X.N).toBase m (V' p))).1 z).2.2.2 := ((contDiff_apply ℝ _ z).comp (contDiff_fst.comp e5)).snd.snd.snd
    exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp e6)).mul contDiff_const).cexp
  have hle : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk (contDiffAt_pi.2 fun z => ((e3 z).of_le hle).contDiffAt) h1.par)
  rw [show (fun p : X.Sp m => (X.Sp.toBase m p).1.1) = fun p => R (U p) from funext e1]
  exact (R.contDiff.comp U.contDiff).contDiffAt

/-! ## 2. The local form -/

/-- **The local form of a function near `p₀`**: `f(p) = F((r, e^{-2πiϑ}, (ã, v)), ũ)`, where `F` satisfies `LevelSmoothOn` for a compact part of the core on which the glued maps are `ũ`. -/
def HasExtForm (p₀ : X.Sp 0) (f : X.Space → ℝ) : Prop := ∃ (K : Set X.Srf.S) (𝒰 : Set (ExtPar X × CoreMap X)) (F : ExtPar X → CoreMap X → ℝ), Core X K ∧ Visible X K p₀ ∧ LevelSmoothOn K 𝒰 F ∧
  (extPar p₀, uOf p₀) ∈ 𝒰 ∧ ∀ᶠ p in 𝓝 p₀, ∀ hp : p ∈ X.O, f (ULift.up ⟨p, hp⟩) = F (extPar p) (uOf p)

/-- A smooth function of finitely many functions with a local form. -/
theorem HasExtForm.comp_smooth {ι : Type} [Fintype ι] {p₀ : X.Sp 0} (hp : p₀ ∈ X.O) {f : ι → X.Space → ℝ} (h : ∀ i, HasExtForm p₀ (f i)) {g : (ι → ℝ) → ℝ} {O : Set (ι → ℝ)} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (h0 : (fun i => f i (ULift.up ⟨p₀, hp⟩)) ∈ O) : HasExtForm p₀ fun x => g fun i => f i x := by
  choose K 𝒰 F h1 h2 h3 h4 h5 using h
  have hd : IsDom (⋃ i, K i) {q : ExtPar X × CoreMap X | ∀ i, q ∈ 𝒰 i} := IsDom.forall fun i => (h3 i).dom.superset (subset_iUnion K i)
  have hF : LevelSmoothOn (⋃ i, K i) {q : ExtPar X × CoreMap X | ∀ i, q ∈ 𝒰 i} fun b u i => F i b u := LevelSmoothOn.pi hd fun i => ((h3 i).superset (subset_iUnion K i)).mono hd fun q hq => hq i
  refine ⟨⋃ i, K i, _, fun b u => g fun i => F i b u, ⟨isCompact_iUnion fun i => (h1 i).1, fun x hx => let ⟨i, hi⟩ := mem_iUnion.1 hx; (h1 i).2 x hi⟩, ?_,
    (hF.mono (hF.preimage hO) fun _ h => h.1).smooth_comp (g := g) fun b u h => hg.contDiffAt (hO.mem_nhds h.2), ⟨h4, ?_⟩, ?_⟩
  · filter_upwards [eventually_all.2 h2] with p a hp x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact a i hp x hi
  · have : (fun i => F i (extPar p₀) (uOf p₀)) = fun i => f i (ULift.up ⟨p₀, hp⟩) := funext fun i => ((h5 i).self_of_nhds hp).symm
    rw [show ((extPar p₀, uOf p₀).1 : ExtPar X) = extPar p₀ from rfl]
    exact this ▸ h0
  · filter_upwards [eventually_all.2 h5] with p a hp
    exact congrArg g (funext fun i => a i hp)

/-- A real function on `O` which is sc-smooth on an open set around `O` is sc-smooth. -/
theorem isScSmoothMap_of_isScSmooth {D : Set (X.Sp 0)} (hD : IsScDomain X.Sp D) (hOD : X.O ⊆ D) {f : X.Sp 0 → ℝ} (h : IsScSmooth (E := X.Sp) (F := ScBanach.const ℝ) D f) :
    X.polyfold.IsScSmoothMap realPolyfold fun x => f x.down.1 := by
  have hO := X.isScRetract
  have hc : Continuous fun z : X.Space => f z.down.1 :=
    (h 0).isSc0.continuousOn_base.comp_continuous (continuous_subtype_val.comp continuous_uliftDown) fun z => hOD z.down.2
  refine LocalPart.isScSmoothOn_real_of_charts isOpen_univ hc.continuousOn fun x _ => ?_
  have himg : (saURetractChart hO ⟨_, X.center_mem⟩) '' univ = X.O := by
    ext w
    constructor
    · rintro ⟨z, -, rfl⟩; exact z.down.2
    · intro hw; exact ⟨ULift.up ⟨w, hw⟩, mem_univ _, rfl⟩
  refine ⟨saURetractChart hO ⟨_, X.center_mem⟩, univ, X.polyfold.isChart_of_mem (mem_singleton _), isOpen_univ, mem_univ _, fun _ _ => ⟨mem_univ _, mem_univ _⟩, ?_⟩
  rw [himg]
  obtain ⟨R, hR⟩ := id hO
  refine (isScSmoothRetractMap_iff_exists hO).2 ⟨fun y _ => mem_univ _, R, hR, ?_⟩
  refine (h.comp R.isScDomain hD R.isScSmooth fun y hy => hOD (hR ▸ R.apply_mem_retract hy)).congr R.isScDomain fun y hy => ?_
  have hRy : R y ∈ X.O := hR ▸ R.apply_mem_retract hy
  classical
  change f (R y) = f ((if h : R y ∈ X.O then ULift.up.{1} (⟨R y, h⟩ : X.O) else ULift.up ⟨_, X.center_mem⟩).down.1)
  rw [dif_pos hRy]

/-- A function with this form for all parameters is sc-smooth. -/
theorem isScSmoothMap_of_form {K : Set X.Srf.S} (hK : Core X K) {F : ExtPar X → CoreMap X → ℝ} (h : LevelSmoothOn K univ F) : X.polyfold.IsScSmoothMap realPolyfold fun x => F (extPar x.down.1) (uOf x.down.1) := by
  have hN : IsOpen {p : X.Sp 0 | p.1 ∈ glueOpen X.hB} := (isOpen_glueOpen X.hB).preimage continuous_fst
  have h1 : IsScSmooth (E := X.Sp) (F := ScBanach.const ℝ) {p : X.Sp 0 | p.1 ∈ glueOpen X.hB} fun p => F (extPar p) (uOf p) := by
    refine isScSmooth_of_contDiffOn hN fun m p hp => ?_
    have h2 := h.contDiffAt (Nat.le_add_left 1 m) (isFam_extPar m hK.2 hp) (mem_univ _)
    rw [Nat.cast_add, Nat.cast_one] at h2
    exact h2.contDiffWithinAt
  exact isScSmoothMap_of_isScSmooth (isScDomain_quad hN) (fun p hp => ⟨(mem_glueDom hp).1, r_nonneg hp⟩) (h1.of_subset (isScDomain_quad hN) inter_subset_left)

/-! ## 3. The group -/

theorem norm_dirOf (z : IfacePair X.B) (p : X.Sp 0) : ‖dirOf z p‖ = 1 := by
  rw [dirOf, Complex.norm_exp]; simp

/-- The angles of `g ∗ p`. -/
theorem exists_dirOf_act (g : X.Aut) (z' : IfacePair X.B) : ∃ (z : IfacePair X.B) (c : ℂ), ∀ p : X.Sp 0, dirOf z' (act g p) = c * dirOf z p := by
  obtain ⟨θ, hθ, -⟩ := BuildingFamily.exists_pulled' X.h₀ X.hP g.symm
  obtain ⟨⟨z₁, z₂⟩, hz⟩ := z'
  have hn₁ : z₁ ∈ X.Srf.nodalPts := by
    obtain ⟨c, y, rfl, -⟩ := mem_nodes_sigma.1 hz.1
    exact mem_nodalPts_sigma.2 y.2
  have hn₂ : z₂ ∈ X.Srf.nodalPts := by
    obtain ⟨c, y, -, rfl⟩ := mem_nodes_sigma.1 hz.1
    exact mem_nodalPts_sigma.2 (partner y).2
  have key : ∀ p : X.Sp 0, ∃ h : X.B.IsIface (g.symm.φ.φ z₁) (g.symm.φ.φ z₂), Complex.exp (-2 * Real.pi * θ z₁ * Complex.I) * Complex.exp (-2 * Real.pi * θ z₂ * Complex.I) * dirOf ⟨(z₁, z₂), hz⟩ (act g p) =
      dirOf ⟨(_, _), h⟩ p := fun p => by
    obtain ⟨w₁, hw₁⟩ := (chart_hol (𝔅 := X.𝓕.𝔅) z₁).dφ_surjective 1
    obtain ⟨w₂, hw₂⟩ := (chart_hol (𝔅 := X.𝓕.𝔅) z₂).dφ_surjective (dirOf ⟨(z₁, z₂), hz⟩ (act g p))
    have h1 : ((w₁, w₂) : E2 × E2) ∈ angleOf δ X.𝓕.𝔅 X.hB (act g p).1.2.2 z₁ z₂ := (mem_angleOf _).2 ⟨hz, 1, one_pos, by rw [hw₁, hw₂, one_mul, Complex.ofReal_one, one_mul]; rfl⟩
    have h1' := (Set.ext_iff.1 ((X.𝓕.smulP_isPullOf X.h₀ g (X.hP g) p).2 z₁ z₂) _).1 h1
    obtain ⟨h, r, hr, h2⟩ := (mem_angleOf _).1 h1'
    rw [hθ.dφ z₁ hn₁, hθ.dφ z₂ hn₂, hw₁, hw₂, mul_one, ← mul_assoc] at h2
    refine ⟨h, ?_⟩
    have h3 : _ = (r : ℂ) * dirOf ⟨(_, _), h⟩ p := h2
    have hu : ∀ t : ℝ, ‖Complex.exp (-2 * Real.pi * t * Complex.I)‖ = 1 := fun t => by rw [Complex.norm_exp]; simp
    have h4 := congrArg norm h3
    rw [norm_mul, norm_mul, hu, hu, norm_dirOf, norm_mul, norm_dirOf, Complex.norm_real, Real.norm_of_nonneg hr.le] at h4
    rw [h3, show r = 1 by linarith, Complex.ofReal_one, one_mul]
  obtain ⟨h, -⟩ := key X.center
  refine ⟨⟨(_, _), h⟩, (Complex.exp (-2 * Real.pi * θ z₁ * Complex.I) * Complex.exp (-2 * Real.pi * θ z₂ * Complex.I))⁻¹, fun p => ?_⟩
  obtain ⟨h', h1⟩ := key p
  rw [← h1, inv_mul_cancel_left₀ (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))]

/-- **The parameters of `g ∗ p`** are a smooth function of those of `p`. -/
theorem exists_extPar_act (g : X.Aut) : ∃ T : ExtPar X → ExtPar X, ContDiff ℝ ∞ T ∧ ∀ p, extPar (act g p) = T (extPar p) := by
  choose z c h using exists_dirOf_act g
  refine ⟨fun b => (b.1, fun z' => c z' * b.2.1 (z z'), X.𝓕.S.smulAll (isoMulti g (X.hP g)) b.2.2), contDiff_fst.prodMk (ContDiff.prodMk ?_ ((GluingSystem.contDiff_smulAll _).comp (contDiff_snd.comp contDiff_snd))), fun p => ?_⟩
  · exact contDiff_pi.2 fun z' => contDiff_const.mul ((contDiff_apply ℝ ℂ (z z')).comp (contDiff_fst.comp contDiff_snd))
  · exact Prod.ext rfl (Prod.ext (funext fun z' => h z' p) (BuildingFamily.famPar_smulP X.h₀ X.hP X.hL g p))

theorem uOf_act (g : X.Aut) (p : X.Sp 0) {y : X.Srf.S} (hy : y ∉ X.B.punct) : uOf (act g p) y = uOf p (g.symm.φ.φ y) := (X.𝓕.smulP_isPullOf X.h₀ g (X.hP g) p).1 y hy

theorem act_symm_mem (g : X.Aut) (y : X.Srf.S) : (y ∈ X.B.punct ↔ g.symm.φ.φ y ∈ X.B.punct) ∧ (y ∈ X.Srf.nodalPts ↔ g.symm.φ.φ y ∈ X.Srf.nodalPts) := by
  exact ⟨((g.symm.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt ∅).punct y).symm, (Set.ext_iff.1 g.symm.φ.preimage_nodalPts y).symm⟩

theorem symm_apply (g : X.Aut) (y : X.Srf.S) : g.φ.φ (g.symm.φ.φ y) = y := NodedSurface.Iso.φ_symm_apply g.φ y

/-- The points at which the glued map of `g ∗ p` is `ũ` are the images of those for `p`. -/
theorem visible_act (g : X.Aut) {p₀ : X.Sp 0} {K : Set X.Srf.S} (h : Visible X K (act g p₀)) (hK : ∀ x ∈ K, x ∉ X.B.punct) : Visible X (g.symm.φ.φ '' K) p₀ := by
  have hc : Continuous (act g) := (continuous_of_isScSmooth (isScSmooth_act g))
  filter_upwards [hc.continuousAt.eventually h] with p a hp x hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨b1, b2⟩ := a (act_mem g hp) y hy
  have hy' : g.symm.φ.φ y ∉ X.B.punct := fun h => hK y hy ((act_symm_mem g y).1.2 h)
  have b3 : g.symm.φ.φ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) := by
    refine (BuildingFamily.mem_dom_smulP X.h₀ X.hP X.hL g (mem_glueDom hp) (goodAt hp).param _).1 ?_
    rw [symm_apply]; exact b1
  refine ⟨b3, ?_⟩
  have b4 := BuildingFamily.repVal_smulP (L := X.L) (β := X.β) X.h₀ X.hP X.hL g (mem_glueDom hp) (goodAt hp).param b3 hy'
  rw [symm_apply] at b4
  have hfl : flo X.hB y = flo X.hB (g.symm.φ.φ y) := Fin.ext (g.symm.floor y).symm
  have b2' : repVal X.𝓕.𝔅 X.L X.β (act g p).1 y = tShift (gluedShift p.1.1 (flo X.hB y)) (uOf (act g p) y) := b2
  rw [← b4]
  refine b2'.trans ?_
  rw [uOf_act g p (hK y hy), hfl]

/-- **The local form of `p ↦ f(g ∗ p)`.** -/
theorem HasExtForm.act (g : X.Grp) {p₀ : X.Sp 0} (hp₀ : p₀ ∈ X.O) {f : X.Space → ℝ} (h : HasExtForm (ChartData.act g.down p₀) f) : HasExtForm p₀ fun x => f (g • x) := by
  obtain ⟨K, 𝒰, F, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨T, hT, hT'⟩ := exists_extPar_act g.down
  set e := g.down.symm.φ.φ with he
  have hc : Continuous (ChartData.act (X := X) g.down) := (continuous_of_isScSmooth (isScSmooth_act g.down))
  have h6 := h3.comp_map (B' := ExtPar X) (S' := X.Srf.S) (M' := ℝ × RN X.N) (K' := e '' K) (O := univ) isOpen_univ (c := T) hT.contDiffOn (θ := fun _ x => e x)
    (fun b _ x _ => (g.down.symm.φ.φ.contMDiff.contMDiffAt).comp (b, x) contMDiffAt_snd) (fun _ _ x hx => mem_image_of_mem _ hx) (q := fun q => q.2.2) (fun _ _ _ _ _ => contMDiffAt_snd.snd)
  have hu : ∀ p, EqOn (uOf (ChartData.act g.down p)) (fun x => uOf p (e x)) K := fun p x hx => uOf_act g.down p fun h => h1.2 x hx (Or.inl h)
  refine ⟨e '' K, _, _, ⟨h1.1.image g.down.symm.φ.φ.continuous, ?_⟩, visible_act g.down h2 fun x hx h => h1.2 x hx (Or.inl h), h6, ⟨mem_univ _, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ h
    exact h1.2 x hx (h.imp (act_symm_mem g.down x).1.2 (act_symm_mem g.down x).2.2)
  · rw [hT'] at h4
    exact h3.dom.congr h4 (hu p₀)
  · have h7 : ∀ᶠ p in 𝓝 (ChartData.act g.down p₀), (extPar p, uOf p) ∈ 𝒰 := h3.dom.isOpen (isFam_extPar 0 h1.2 (p := ChartData.act g.down p₀) (mem_glueDom (act_mem g.down hp₀)).1) h4
    filter_upwards [hc.continuousAt.eventually h5, hc.continuousAt.eventually h7] with p a b hp
    refine (a (act_mem g.down hp)).trans ?_
    rw [hT'] at b ⊢
    exact h3.eq_of_eqOn b (hu p)

/-! ## 4. Functions which do not see the ends -/

variable (X) in
/-- **The function `f` on `O` does not see the ends**: `f(p) = f(q)` if `Ψ(p)`, `Ψ(q)` have the same domain and agree to depth `L`, where `L` depends on the discs. -/
def IsBlindChart (f : X.Space → ℝ) : Prop := ∀ d, X.IsDiscs d → ∃ L : ℝ, ∀ p q : X.O, AgreesToDepth d L p q → f (ULift.up q) = f (ULift.up p)

theorem finite_freePts (X : ChartData δ) : X.freePts.Finite := X.hB.finite_neg.union X.hB.finite_pos

/-- It is enough to have the condition for one open set around the free punctures. -/
theorem IsBlindChart.of_open {f : X.Space → ℝ} {W : Set X.Srf.S} (hW : IsOpen W) (h : X.freePts ⊆ W) (hf : ∀ p q : X.O, AgreesOff W p q → f (ULift.up q) = f (ULift.up p)) : IsBlindChart X f := fun d hd => by
  obtain ⟨L, hL⟩ := exists_discPart_subset_open X.finite_freePts hd hW h
  exact ⟨L, fun p q hpq => hf p q (hpq.mono hL)⟩

/-- **The action of the group** and the points which agree. -/
theorem AgreesOff.act (g : X.Aut) {S S' : Set X.Srf.S} (hS : ∀ y ∈ S, g.φ.φ y ∈ S') {p q : X.O} (h : AgreesOff S p q) :
    AgreesOff S' (⟨ChartData.act g p.1, act_mem g p.2⟩ : X.O) ⟨ChartData.act g q.1, act_mem g q.2⟩ := by
  obtain ⟨h1, e, h2, h3⟩ := h
  have hm : ∀ (p : X.O) (y : X.Srf.S), y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (ChartData.act g p.1).1) ↔ g.symm.φ.φ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1.1) := fun p y => by
    have := BuildingFamily.mem_dom_smulP X.h₀ X.hP X.hL g (mem_glueDom p.2) (goodAt p.2).param (g.symm.φ.φ y)
    rwa [symm_apply] at this
  let Fp := famIso g p.2 (act_mem g p.2) rfl
  let Fq := famIso g q.2 (act_mem g q.2) rfl
  have hFp : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1.1), Fp.φ.φ (pr p.1 y) = pr (ChartData.act g p.1) (g.φ.φ y) := fun y hy => famIso_pr g p.2 (act_mem g p.2) rfl hy
  have hFq : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q.1.1), Fq.φ.φ (pr q.1 y) = pr (ChartData.act g q.1) (g.φ.φ y) := fun y hy => famIso_pr g q.2 (act_mem g q.2) rfl hy
  have hinv : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (ChartData.act g p.1).1), Fp.symm.φ.φ (pr (ChartData.act g p.1) y) = pr p.1 (g.symm.φ.φ y) := fun y hy => by
    have h4 := hFp _ ((hm p y).1 hy)
    rw [symm_apply] at h4
    rw [← h4]
    exact NodedSurface.Iso.symm_φ_apply Fp.φ _
  refine ⟨Set.ext fun y => ((hm p y).trans (by rw [h1])).trans (hm q y).symm, (Fp.symm.φ.trans e).trans Fq.φ, fun y hy => ?_, ?_⟩
  · have hy' := (hm p y).1 hy
    have h4 := hFq _ (h1 ▸ hy')
    rw [symm_apply] at h4
    exact (congrArg Fq.φ.φ ((congrArg e.φ (hinv y hy)).trans (h2 _ hy'))).trans h4
  · have k1 := Fp.symm.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt ∅
    have k2 := Fq.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt ∅
    refine ((k1.trans h3).trans k2).mono ?_
    rintro ζ ((hζ | hζ) | hζ)
    · exact absurd hζ (notMem_empty _)
    · intro y hy hyζ
      have h5 : g.symm.φ.φ y ∈ S := hζ _ ((hm p y).1 hy) (by rw [← hinv y hy, hyζ])
      have := hS _ h5
      rwa [symm_apply] at this
    · exact absurd hζ (notMem_empty _)

theorem IsBlindChart.act (g : X.Grp) {f : X.Space → ℝ} (h : IsBlindChart X f) : IsBlindChart X fun x => f (g • x) := fun d hd => by
  obtain ⟨L, hL⟩ := h d hd
  have hW : IsOpen (g.down.φ.φ ⁻¹' discPart d X.freePts L) := (isOpen_discPart d _ L).preimage g.down.φ.φ.continuous
  have hfree : X.freePts ⊆ g.down.φ.φ ⁻¹' discPart d X.freePts L := fun z hz => subset_discPart hd L (by
    have hc := g.down.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt ∅
    exact hz.imp (hc.neg z).2 (hc.pos z).2)
  obtain ⟨L', hL'⟩ := exists_discPart_subset_open X.finite_freePts hd hW hfree
  exact ⟨L', fun p q hpq => hL _ _ (AgreesOff.act g.down (S' := discPart d X.freePts L) (fun y hy => hL' hy) hpq)⟩

variable (X) in
/-- **The functions on a chart which are used for the cut-offs**: sc-smooth, they do not see the ends, and they have the local form above at all points. -/
structure ChartFn (f : X.Space → ℝ) : Prop where
  smooth : X.polyfold.IsScSmoothMap realPolyfold f
  blind : IsBlindChart X f
  form : ∀ p₀ ∈ X.O, HasExtForm p₀ f

theorem ChartFn.act (g : X.Grp) {f : X.Space → ℝ} (h : ChartFn X f) : ChartFn X fun x => f (g • x) :=
  ⟨h.smooth.comp (smooth_smul g), h.blind.act g, fun _ hp => (h.form _ (act_mem g.down hp)).act g hp⟩

/-- Finite sums. -/
theorem ChartFn.sum {ι : Type*} [Finite ι] (s : Finset ι) {f : ι → X.Space → ℝ} (h : ∀ i, ChartFn X (f i)) : ChartFn X fun x => ∑ i ∈ s, f i x where
  smooth := LocalPart.real_finsetSum s isOpen_univ fun i _ => (h i).smooth
  blind d hd := by
    choose L hL using fun i => (h i).blind d hd
    obtain ⟨M, hM⟩ := (Set.finite_range L).bddAbove
    exact ⟨M, fun p q hpq => Finset.sum_congr rfl fun i _ => hL i p q (hpq.anti (hM ⟨i, rfl⟩))⟩
  form p₀ hp := by
    let _ := Fintype.ofFinite ι
    let e := Fintype.equivFin ι
    have h1 := HasExtForm.comp_smooth hp (f := fun j => f (e.symm j)) (fun j => (h _).form p₀ hp) (g := fun v => ∑ i ∈ s, v (e i)) isOpen_univ
      (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ (e i)).contDiffOn (mem_univ _)
    simpa only [Equiv.symm_apply_apply] using h1

/-! ## 5. The functions -/

/-- A smooth function `h ≥ 0` on a finite-dimensional space with `h = 0` only at a given point. -/
theorem exists_sq_dist {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (v₀ : V) : ∃ h : V → ℝ, ContDiff ℝ ∞ h ∧ (∀ v, 0 ≤ h v) ∧ ∀ v, h v = 0 ↔ v = v₀ :=
  ⟨fun v => ‖toEuclidean (v - v₀)‖ ^ 2, (toEuclidean.contDiff.comp (contDiff_id.sub contDiff_const)).norm_sq ℝ, fun _ => sq_nonneg _, fun v => by
    rw [sq_eq_zero_iff, norm_eq_zero, map_eq_zero_iff _ toEuclidean.injective, sub_eq_zero]⟩

/-- **The functions of the parameters.** -/
theorem chartFn_par {h : ExtPar X → ℝ} (hh : ContDiff ℝ ∞ h) : ChartFn X fun x => h (extPar x.down.1) := by
  have h1 : LevelSmoothOn (∅ : Set X.Srf.S) univ fun (b : ExtPar X) (_ : CoreMap X) => h b := (levelSmoothOn_param isOpen_univ hh.contDiffOn).mono isDom_univ fun _ _ => mem_univ _
  refine ⟨isScSmoothMap_of_form (core_empty X) h1, ?_, fun p₀ _ => ⟨∅, univ, _, core_empty X, visible_empty p₀, h1, mem_univ _, Eventually.of_forall fun _ _ => rfl⟩⟩
  have hA : (⋃ i, (X.A.Υ i : Set X.Srf.S)).Finite := finite_iUnion fun i => (X.A.Υ i).finite_toSet
  refine .of_open hA.isClosed.isOpen_compl (fun z hz h' => ?_) fun p q hpq => ?_
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    exact X.A.off i z hi (hz.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h))
  · have hA' : ∀ i, ∀ υ ∈ X.A.Υ i, υ ∉ (⋃ i, (X.A.Υ i : Set X.Srf.S))ᶜ := fun i υ hυ h' => h' (mem_iUnion.2 ⟨i, hυ⟩)
    exact congrArg h (Prod.ext (hpq.r_eq hA') (Prod.ext (funext fun z => hpq.dirOf_eq z) hpq.famPar_eq))

/-- **The functions of the value `ũ(y)`**, cut off in the parameters `(ã, v)`. -/
theorem chartFn_eval {y : X.Srf.S} (hy : y ∉ X.B.punct ∪ X.Srf.nodalPts) {W : Set (ParOf X)} (hW : ∀ p ∈ X.O, X.𝓕.famPar p ∈ W →
    y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) ∧ repVal X.𝓕.𝔅 X.L X.β p.1 y = tShift (gluedShift p.1.1 (flo X.hB y)) (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y))
    {l : ParOf X → ℝ} (hl : ContDiff ℝ ∞ l) (hlW : tsupport l ⊆ interior W) {h : ℝ × RN X.N → ℝ} (hh : ContDiff ℝ ∞ h) : ChartFn X fun x => l (X.𝓕.famPar x.down.1) * h (uOf x.down.1 y) := by
  have hK : Core X {y} := ⟨isCompact_singleton, fun x hx => by rw [mem_singleton_iff.1 hx]; exact hy⟩
  have hl' : ContDiff ℝ ∞ fun b : ExtPar X => l b.2.2 := hl.comp (contDiff_snd.comp contDiff_snd)
  have h0 : ∀ K : Set X.Srf.S, LevelSmoothOn K univ fun (b : ExtPar X) (_ : CoreMap X) => l b.2.2 := fun K => (levelSmoothOn_param isOpen_univ hl'.contDiffOn).mono isDom_univ fun _ _ => mem_univ _
  have h1 : LevelSmoothOn ({y} : Set X.Srf.S) univ fun (b : ExtPar X) (u : CoreMap X) => l b.2.2 * h (u y) := by
    have h2 : LevelSmoothOn (B := ExtPar X) (M := ℝ × RN X.N) ({y} : Set X.Srf.S) {q | q.1 ∈ univ} fun _ u => u y := levelSmoothOn_eval isOpen_univ (x := fun _ => y) (fun _ _ => contMDiffAt_const) fun _ _ => rfl
    exact (h0 _).mul ((h2.mono isDom_univ fun _ _ => mem_univ _).smooth_comp (g := h) fun _ _ _ => hh.contDiffAt)
  refine ⟨isScSmoothMap_of_form hK h1, ?_, fun p₀ hp₀ => ?_⟩
  · have hA : ((⋃ i, (X.A.Υ i : Set X.Srf.S)) ∪ {y}).Finite := (finite_iUnion fun i => (X.A.Υ i).finite_toSet).union (finite_singleton y)
    have hf : ∀ z ∈ X.freePts, z ∈ X.B.punct := fun z hz => hz.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)
    refine .of_open hA.isClosed.isOpen_compl (fun z hz h' => ?_) fun p q hpq => ?_
    · rcases h' with h' | rfl
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h'
        exact X.A.off i z hi (hf z hz)
      · exact hy (Or.inl (hf z hz))
    · have hA' : ∀ i, ∀ υ ∈ X.A.Υ i, υ ∉ ((⋃ i, (X.A.Υ i : Set X.Srf.S)) ∪ {y})ᶜ := fun i υ hυ h' => h' (Or.inl (mem_iUnion.2 ⟨i, hυ⟩))
      change l (X.𝓕.famPar q.1) * _ = l (X.𝓕.famPar p.1) * _
      rw [hpq.famPar_eq]
      by_cases h3 : l (X.𝓕.famPar p.1) = 0
      · rw [h3, zero_mul, zero_mul]
      · have h4 : X.𝓕.famPar p.1 ∈ W := interior_subset (hlW (subset_tsupport _ h3))
        obtain ⟨a1, a2⟩ := hW p.1 p.2 h4
        obtain ⟨-, a3⟩ := hW q.1 q.2 (hpq.famPar_eq ▸ h4)
        exact congrArg (fun w => l (X.𝓕.famPar p.1) * h w) (hpq.mapOf_eq hA' (fun h => hy (Or.inl h)) (fun h' => h' (Or.inr rfl)) a1 a2 a3)
  · have hc : ContinuousAt (fun p : X.Sp 0 => X.𝓕.famPar p) p₀ :=
      (continuousOn_of_isScSmooth isScSmooth_famPar).continuousAt (((isOpen_glueOpen X.hB).preimage continuous_fst).mem_nhds (mem_glueDom hp₀).1)
    by_cases h3 : X.𝓕.famPar p₀ ∈ tsupport l
    · refine ⟨{y}, univ, _, hK, ?_, h1, mem_univ _, Eventually.of_forall fun _ _ => rfl⟩
      filter_upwards [hc.eventually (isOpen_interior.mem_nhds (hlW h3))] with p a hp x hx
      rw [mem_singleton_iff.1 hx]
      exact hW p hp (interior_subset a)
    · refine ⟨∅, univ, _, core_empty X, visible_empty p₀, h0 ∅, mem_univ _, ?_⟩
      filter_upwards [hc.eventually ((isClosed_tsupport l).isOpen_compl.mem_nhds h3)] with p a hp
      have h4 : l (X.𝓕.famPar p) = 0 := image_eq_zero_of_notMem_tsupport a
      change l (X.𝓕.famPar p) * _ = l (X.𝓕.famPar p)
      rw [h4, zero_mul]

variable (X) in
/-- **The functions `f_i`**: `G`-invariant functions `≥ 0` which do not see the ends, with the local form `F((r, e^{-2πiϑ}, (ã, v)), ũ)`, whose only common zero is the centre. -/
theorem exists_chartFns : ∃ (ι : Type) (f : ι → X.Space → ℝ), (∀ i, ChartFn X (f i)) ∧ (∀ i x, 0 ≤ f i x) ∧ (∀ i, f i X.centerPt = 0) ∧ (∀ i (g : X.Grp) x, f i (g • x) = f i x) ∧
    ∀ x, (∀ i, f i x = 0) → x = X.centerPt := by
  classical
  let _ : Fintype X.Grp := Fintype.ofFinite _
  -- the functions before the average
  suffices H : ∃ (ι : Type) (f : ι → X.Space → ℝ), (∀ i, ChartFn X (f i)) ∧ (∀ i x, 0 ≤ f i x) ∧ (∀ i, f i X.centerPt = 0) ∧ ∀ x, (∀ i, f i x = 0) → x = X.centerPt by
    obtain ⟨ι, f, h1, h2, h3, h4⟩ := H
    have hcen : ∀ g : X.Grp, g • X.centerPt = X.centerPt := fun g => smul_eq_iff.2 (act_center g.down).symm
    refine ⟨ι, fun i x => ∑ g : X.Grp, f i (g • x), fun i => ChartFn.sum _ fun g => (h1 i).act g, fun i x => Finset.sum_nonneg fun g _ => h2 i _, fun i => Finset.sum_eq_zero fun g _ => by rw [hcen, h3],
      fun i g x => ?_, fun x hx => h4 x fun i => ?_⟩
    · refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun k => ?_
      rw [Equiv.coe_mulRight, mul_smul]
    · have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun g _ => h2 i (g • x)).1 (hx i) 1 (Finset.mem_univ _)
      rwa [one_smul] at h5
  obtain ⟨h₀, a1, a2, a3⟩ := exists_sq_dist (extPar X.center)
  choose W hW hW' using fun y : {y : X.Srf.S // y ∉ X.B.punct ∪ X.Srf.nodalPts} => exists_visible (X := X) y.2
  choose l hl using fun y => exists_contDiff_tsupport_subset (n := ⊤) (interior_mem_nhds.2 (hW y))
  choose k b1 b2 b3 using fun y : {y : X.Srf.S // y ∉ X.B.punct ∪ X.Srf.nodalPts} => exists_sq_dist (uOf X.center y.1)
  refine ⟨Option {y : X.Srf.S // y ∉ X.B.punct ∪ X.Srf.nodalPts}, fun i x => i.elim (h₀ (extPar x.down.1)) fun y => l y (X.𝓕.famPar x.down.1) * k y (uOf x.down.1 y.1), ?_, ?_, ?_, fun x hx => ?_⟩
  · rintro (_ | y)
    · exact chartFn_par a1
    · exact chartFn_eval y.2 (hW' y) (hl y).2.2.1 (hl y).1 (b1 y)
  · rintro (_ | y) x
    · exact a2 _
    · exact mul_nonneg ((hl y).2.2.2.1 (mem_range_self _)).1 (b2 y _)
  · rintro (_ | y)
    · exact (a3 _).2 rfl
    · change _ * k y (uOf X.center y.1) = 0
      rw [(b3 y _).2 rfl, mul_zero]
  · have h1 : extPar x.down.1 = extPar X.center := (a3 _).1 (hx none)
    have hf : X.𝓕.famPar x.down.1 = X.𝓕.famPar X.center := congrArg (fun b : ExtPar X => b.2.2) h1
    refine ULift.ext _ _ (Subtype.ext (eq_center_of x.down.2 (congrArg (fun b : ExtPar X => b.1) h1) hf (fun z => congrFun (congrArg (fun b : ExtPar X => b.2.1) h1) z) fun y hy => ?_))
    have h2 : l ⟨y, hy⟩ (X.𝓕.famPar x.down.1) * k ⟨y, hy⟩ (uOf x.down.1 y) = 0 := hx (some ⟨y, hy⟩)
    rw [hf, (hl ⟨y, hy⟩).2.2.2.2, one_mul] at h2
    exact (b3 ⟨y, hy⟩ _).1 h2

end ChartData

end SFT
