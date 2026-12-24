import GWMemoir.General.DomainFamilyThaw
import GWMemoir.General.DeligneMumford

/-!
# The family of a deformation with frozen gluing parameters

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, pp. 19–20: "freezing the gluing parameters", the partial Kodaira differential.

Let `(a, v) ↦ α_{(a, v)}` be the family of a good deformation and a small disk structure, and
`o₀ = (a₀, v₀)`.  On the fixed noded surface `Y = α_{o₀}` there is a smooth family of structures `j*(b, w)`,
`(b, w) ∈ N(a₀) × E`, and there are isomorphisms `(Y, j*(b, w)) → α_{o₀ + (b, w)}`.

## Main results

* `LocalFamily.Short`: the gluing parameters in `O` are so small that the gluing can be done with smaller discs.
* `LocalFamily.frozenBase`, `LocalFamily.frozenTwist`, `LocalFamily.gpar`.
* **`LocalFamily.frozenJ`**: the structures `j*(b, w)`; `frozenJ_zero`, **`eventually_smoothJ_frozenJ`**.
* **`LocalFamily.frozenFamily`**: a term of `FrozenFamily`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure FrozenBase

/-- Smoothness depends only on the germ of the family. -/
lemma smoothJ_congr {W M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace M] [ChartedSpace E2 M]
    [IsManifold 𝓘(ℝ, E2) ∞ M] {j j' : W → AlmostComplexStructure E2 M} {w₀ : W} (h : SmoothJ j w₀)
    (e : ∀ᶠ w in 𝓝 w₀, j' w = j w) : SmoothJ j' w₀ := by
  refine smoothJ_of_intertwines h fun y₀ => ⟨Prod.snd, contMDiffAt_snd, immersive_id, ?_⟩
  filter_upwards [(continuousAt_fst (p := (w₀, y₀))).eventually e] with z hz
  rw [hz]
  exact intertwines_id

namespace LocalFamily

variable {L : Type} {α : MarkedSurface L} (F : LocalFamily α) (κ : GluingProfile)

/-- The gluing parameters in `O` are so small that one can glue with the smaller discs `|z_x| ≤ 1/2`. -/
def Short : Prop := ∀ o : F.O, IsShort twoScale (F.c κ o)

variable {F κ} (hs : F.Short κ) (o₀ : F.O)

/-- The surface `Y = α_{o₀}` as a frozen surface. -/
def frozenBase : FrozenBase α.X (F.surf κ o₀).X :=
  FrozenBase.ofIso twoScale (hs o₀) (F.agreesOn o₀) (NodalSurface.Iso.refl _)

/-- A family of twists of the necks of `α_{o₀}`. -/
def frozenTwist : TwistFamily (frozenBase hs o₀).𝒟 (frozenBase hs o₀).c₀ := (exists_twistFamily _ _).some

variable (F κ) in
/-- The structure `j(v)` and the parameters `4 c(a)`, for the smaller discs. -/
def gpar (o : F.O) : GluePar (inner F.𝒟 twoScale) :=
  (⟨F.𝔡.j o.1.2, inner_agreesOn (F.agreesOn o)⟩, innerPar twoScale (F.c κ o))

lemma frozenBase_q {p : α.X.S} (hp : p ∈ (inner F.𝒟 twoScale).dom (innerPar twoScale (F.c κ o₀))) :
    (frozenBase hs o₀).q p = F.𝒟.proj (F.c κ o₀) p := ofIso_q (hs o₀) (F.agreesOn o₀) _ hp

lemma frozenBase_at_eq_zero {x : nodalPts α.X} : (frozenBase hs o₀).c₀.at' x = 0 ↔ (F.c κ o₀).at' x = 0 :=
  innerPar_eq_zero_iff (hs o₀) x

/-- The points outside of the discs of `𝒟` are free. -/
lemma free_of_notMem {p : α.X.S} (hp : ∀ x, p ∉ F.𝒟.cdisk x 1) : (frozenBase hs o₀).Free p := fun x _ h =>
  hp x (disk_subset_cdisk _ _ (inner_cdisk_subset (l := twoScale) x h))

include hs in
lemma smooth_gpar {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {τ : W → F.O} {w₀ : W}
    (hτ : ContDiffAt ℝ ∞ (fun w => (τ w).1) w₀) :
    SmoothJ (fun w => (F.gpar κ (τ w)).1.1) w₀ ∧ ContDiffAt ℝ ∞ (fun w => (F.gpar κ (τ w)).2.1) w₀ := by
  constructor
  · exact SmoothFamilyAt.comp (A := fun v => (F.𝔡.j v).J) (F.smoothJ (τ w₀)) (contDiffAt_snd.comp w₀ hτ)
  · have h1 : ContDiffAt ℝ ∞ (fun w e => (twoScale.1 : ℂ) ^ 2 * κ.const ((τ w).1.1 e)) w₀ :=
      contDiffAt_pi.2 fun e => contDiffAt_const.mul (κ.contDiff_const.contDiffAt.comp w₀
        (contDiffAt_pi.1 (contDiffAt_fst.comp w₀ hτ) e))
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun w => funext fun e => ?_)
    refine (innerPar_val (hs (τ w)) e).trans ?_
    rw [c, κ.par_val]; rfl

include hs in
lemma continuous_gpar_snd : Continuous fun o : F.O => (F.gpar κ o).2 :=
  continuous_iff_continuousAt.2 fun o => ContinuousAt.comp (g := innerPar twoScale)
    (continuousAt_innerPar (hs o)) (F.continuous_c κ).continuousAt

lemma eventually_gpar_mem : ∀ᶠ o in 𝓝 o₀, (F.gpar κ o).2.1 ∈ (frozenTwist hs o₀).V :=
  (continuous_gpar_snd hs).continuousAt.eventually (frozenTwist hs o₀).eventually_mem

lemma gpar_isFrozen (t : F.FrozenPar o₀) : (frozenBase hs o₀).IsFrozen (F.gpar κ (shift t)).2 := fun x hx => by
  rw [frozenBase_at_eq_zero] at hx
  refine (innerPar_eq_zero_iff (hs (shift t)) x).2 ?_
  have h1 : κ.const (o₀.1.1 (nodeOf x)) = 0 := (κ.par_val (F.a o₀) (nodeOf x)).symm.trans hx
  have h0 : ∀ a : ℂ, κ.const a = 0 ↔ a = 0 := fun a => by
    cases κ
    · exact gluingConst_eq_zero_iff
    · exact Iff.rfl
  change (κ.par (F.a (shift t))).1 (nodeOf x) = 0
  rw [κ.par_val, h0]
  change o₀.1.1 (nodeOf x) + t.1.1.1 (nodeOf x) = 0
  rw [h0] at h1
  rw [h1, t.1.1.2 _ h1, add_zero]

open Classical in
/-- **The structures `j*(b, w)`** on `Y = α_{o₀}`. -/
def frozenJ (w : F.Npar o₀ × F.𝔡.E) : AlmostComplexStructure E2 (F.surf κ o₀).X.S :=
  if h : ((o₀.1.1 + w.1.1, o₀.1.2 + w.2) : F.Param) ∈ F.O then K (frozenTwist hs o₀) (F.gpar κ ⟨_, h⟩)
  else (F.surf κ o₀).X.j

lemma frozenJ_shift (t : F.FrozenPar o₀) : frozenJ hs o₀ t.1 = K (frozenTwist hs o₀) (F.gpar κ (shift t)) :=
  dif_pos t.2

lemma shift_zero : shift (F.frozenZero o₀) = o₀ := Subtype.ext (by
  change ((o₀.1.1 + ((0 : F.Npar o₀ × F.𝔡.E).1 : α.X.nodes → ℂ), o₀.1.2 + (0 : F.Npar o₀ × F.𝔡.E).2) : F.Param) = o₀.1
  refine Prod.ext ?_ ?_ <;> simp)

lemma frozenJ_zero : frozenJ hs o₀ 0 = (F.surf κ o₀).X.j := by
  refine (frozenJ_shift hs o₀ (F.frozenZero o₀)).trans ?_
  rw [shift_zero]
  exact K_base (frozenTwist hs o₀)

/-- The parameter `o₀ + (b, w)`. -/
def addPar (w : F.Npar o₀ × F.𝔡.E) : F.Param := (o₀.1.1 + w.1.1, o₀.1.2 + w.2)

lemma contDiff_addPar : ContDiff ℝ ∞ (addPar o₀) :=
  (contDiff_const.add (((F.Npar o₀).subtypeL.restrictScalars ℝ).contDiff.comp contDiff_fst)).prodMk
    (contDiff_const.add contDiff_snd)

lemma addPar_zero : addPar o₀ (0 : F.Npar o₀ × F.𝔡.E) = o₀.1 := congrArg Subtype.val (shift_zero o₀)

/-- **The structures `j*(b, w)` depend smoothly on `(b, w)`.** -/
theorem eventually_smoothJ_frozenJ : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), SmoothJ (frozenJ hs o₀) w := by
  classical
  have h1 : ∀ᶠ o : F.Param in 𝓝 o₀.1, ∃ h : o ∈ F.O, (F.gpar κ ⟨o, h⟩).2.1 ∈ (frozenTwist hs o₀).V := by
    have := eventually_gpar_mem hs o₀
    rw [nhds_subtype, eventually_comap] at this
    filter_upwards [this, F.isOpen_O.mem_nhds o₀.2] with o h2 h3
    exact ⟨h3, h2 ⟨o, h3⟩ rfl⟩
  have h2 : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), ∃ h : addPar o₀ w ∈ F.O,
      (F.gpar κ ⟨_, h⟩).2.1 ∈ (frozenTwist hs o₀).V :=
    (contDiff_addPar o₀).continuous.continuousAt.eventually (by rw [addPar_zero]; exact h1)
  filter_upwards [h2.eventually_nhds] with w h3
  obtain ⟨h4, h5⟩ := h3.self_of_nhds
  let τ : F.Npar o₀ × F.𝔡.E → F.O := fun w => if h : addPar o₀ w ∈ F.O then ⟨_, h⟩ else o₀
  have h6 : ∀ᶠ w' in 𝓝 w, (τ w').1 = addPar o₀ w' ∧ frozenJ hs o₀ w' = K (frozenTwist hs o₀) (F.gpar κ (τ w')) := by
    filter_upwards [h3] with w' ⟨h, _⟩
    have e : τ w' = ⟨_, h⟩ := dif_pos h
    exact ⟨by rw [e], by rw [e]; exact dif_pos h⟩
  have h7 : ContDiffAt ℝ ∞ (fun w => (τ w).1) w :=
    (contDiff_addPar o₀).contDiffAt.congr_of_eventuallyEq (h6.mono fun _ h => h.1)
  have e : τ w = ⟨_, h4⟩ := dif_pos h4
  obtain ⟨h8, h9⟩ := smooth_gpar hs h7
  exact smoothJ_congr (smoothJ_K (frozenTwist hs o₀) (τ := fun w => F.gpar κ (τ w))
    (by beta_reduce; rw [e]; exact h5) h8 h9) (h6.mono fun _ h => h.2)

/-! ### The isomorphisms -/

/-- The maps `Y → α_{o₀ + (b, w)}`. -/
def frozenMap (t : F.FrozenPar o₀) (ζ : F.𝒟.Glued (F.c κ o₀)) : F.𝒟.Glued (F.c κ (shift t)) :=
  innerMap F.𝒟 twoScale (F.c κ (shift t)) (thaw (frozenTwist hs o₀) (F.gpar κ (shift t)).2 ζ)

lemma continuous_shift : Continuous (shift : F.FrozenPar o₀ → F.O) :=
  ((contDiff_addPar o₀).continuous.comp continuous_subtype_val).subtype_mk _

lemma eventually_shift_mem : ∀ᶠ t in 𝓝 (F.frozenZero o₀), (F.gpar κ (shift t)).2.1 ∈ (frozenTwist hs o₀).V :=
  (continuous_shift o₀).continuousAt.eventually (by rw [shift_zero]; exact eventually_gpar_mem hs o₀)

/-- Outside of the discs the maps are the natural identification. -/
lemma frozenMap_core (t : F.FrozenPar o₀) {p : α.X.S} (hp : ∀ x, p ∉ F.𝒟.cdisk x 1) :
    frozenMap hs o₀ t (F.𝒟.proj (F.c κ o₀) p) = F.𝒟.proj (F.c κ (shift t)) p := by
  have hin : ∀ c, p ∈ (inner F.𝒟 twoScale).dom c := fun c x _ h =>
    hp x (disk_subset_cdisk _ _ (inner_cdisk_subset (l := twoScale) x (cdisk_mono (c.norm_lt x).le h)))
  have h1 : F.𝒟.proj (F.c κ o₀) p = (frozenBase hs o₀).q p := (frozenBase_q hs o₀ (hin _)).symm
  rw [frozenMap, h1]
  refine (congrArg (innerMap F.𝒟 twoScale (F.c κ (shift t)))
    (thaw_of_free (frozenTwist hs o₀) (free_of_notMem hs o₀ hp))).trans ?_
  exact innerMap_proj (hs (shift t)) (hin _)

lemma frozenMap_zero {p : α.X.S} (hp : p ∈ F.𝒟.dom (F.c κ o₀)) :
    frozenMap hs o₀ (F.frozenZero o₀) (F.𝒟.proj (F.c κ o₀) p) = F.𝒟.proj (F.c κ (shift (F.frozenZero o₀))) p := by
  have key : ∀ (o : F.O) (_ : o = o₀) (_ : (frozenBase hs o₀).IsFrozen (F.gpar κ o).2),
      innerMap F.𝒟 twoScale (F.c κ o) (thaw (frozenTwist hs o₀) (F.gpar κ o).2 (F.𝒟.proj (F.c κ o₀) p)) =
        F.𝒟.proj (F.c κ o) p := by
    intro o h hf
    subst h
    obtain ⟨s, h1, h2⟩ := (frozenBase hs o).exists_q (F.𝒟.proj (F.c κ o) p)
    rw [← h2]
    refine (congrArg (innerMap F.𝒟 twoScale (F.c κ o)) (thaw_q (frozenTwist hs o) (c := (F.gpar κ o).2)
      (frozenTwist hs o).mem hf h1)).trans ?_
    have h3 : (frozenTwist hs o).Φ (F.gpar κ o).2.1 s = s := (frozenTwist hs o).base s
    rw [h3]
    exact (innerMap_proj (hs o) h1).trans (frozenBase_q hs o h1).symm
  exact key _ (shift_zero o₀) (gpar_isFrozen hs o₀ _)

/-- **The surfaces `(Y, j*(b, w))` and `α_{o₀ + (b, w)}` are isomorphic.** -/
theorem exists_iso_frozenMap {t : F.FrozenPar o₀} (ht : (F.gpar κ (shift t)).2.1 ∈ (frozenTwist hs o₀).V) :
    ∃ φ : MarkedSurface.Iso ((F.surf κ o₀).withJ (frozenJ hs o₀ t.1)) (F.surf κ (shift t)),
      ∀ ζ, φ.φ ζ = frozenMap hs o₀ t ζ := by
  obtain ⟨φ₁, h1⟩ := exists_iso_thaw (frozenTwist hs o₀) (c := (F.gpar κ (shift t)).2) ht
    (F.gpar κ (shift t)).1.2 (gpar_isFrozen hs o₀ t)
  obtain ⟨φ₂, h2⟩ := exists_innerIso (l := twoScale) (hs (shift t)) (F.agreesOn (shift t))
  rw [frozenJ_shift]
  refine ⟨⟨φ₁.trans φ₂, fun l => ?_⟩, fun ζ => ?_⟩
  · have h3 : ∀ ζ, (φ₁.trans φ₂).φ ζ = frozenMap hs o₀ t ζ := fun ζ => (h2 _).trans (congrArg _ (h1 ζ))
    change (φ₁.trans φ₂).φ '' (F.𝒟.proj _ '' α.P l) = F.𝒟.proj _ '' α.P l
    refine (image_image _ _ _).trans (image_congr fun p hp => (h3 _).trans (frozenMap_core hs o₀ t fun x hx => ?_))
    exact disjoint_left.1 F.off_marks (mem_union.2 ⟨x, hx⟩) (mem_iUnion_of_mem l hp)
  · exact (h2 _).trans (congrArg _ (h1 ζ))

/-- **The isomorphisms form a core-smooth family.** -/
theorem coreSmoothAt_frozenMap : CoreSmoothAt F.𝒟 F.𝒟 (Subtype.val : F.FrozenPar o₀ → F.Npar o₀ × F.𝔡.E)
    (fun _ => F.c κ o₀) (fun t => F.c κ (shift t)) (frozenMap hs o₀) (F.frozenZero o₀) := by
  intro p₀ hp hn
  set B := frozenBase hs o₀ with hB
  set T := frozenTwist hs o₀ with hT
  obtain ⟨s, h1, h2⟩ := B.exists_q (F.𝒟.proj (F.c κ o₀) p₀)
  let C : F.Npar o₀ × F.𝔡.E → α.X.nodes → ℂ := fun w e => (twoScale.1 : ℂ) ^ 2 * κ.const ((addPar o₀ w).1 e)
  have hC : ContDiff ℝ ∞ C := contDiff_pi.2 fun e => contDiff_const.mul (κ.contDiff_const.comp
    ((contDiff_apply ℝ ℂ e).comp (contDiff_fst.comp (contDiff_addPar o₀))))
  have hCt : ∀ t : F.FrozenPar o₀, C t.1 = (F.gpar κ (shift t)).2.1 := fun t => funext fun e => by
    refine Eq.trans ?_ (innerPar_val (hs (shift t)) e).symm
    rw [c, κ.par_val]; rfl
  have hC0 : C 0 = B.c₀.1 := by
    refine (hCt (F.frozenZero o₀)).trans ?_
    rw [shift_zero]; rfl
  have hpr : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (F.𝒟.proj (F.c κ o₀)) p₀ :=
    GluingRel.contMDiffAt_proj (G := F.𝒟.plumb (F.c κ o₀)) hp
  have hsec : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun p => B.sec h1 (F.𝒟.proj (F.c κ o₀) p)) p₀ :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) p₀ (g := B.sec h1) (f := F.𝒟.proj (F.c κ o₀)) (by rw [← h2]; exact contMDiffAt_sec h1) hpr
  have hsec0 : B.sec h1 (F.𝒟.proj (F.c κ o₀) p₀) = s := by rw [← h2]; exact sec_q h1
  refine ⟨fun z => T.Φ (C z.1) (B.sec h1 (F.𝒟.proj (F.c κ o₀) z.2)), ?_, ?_, ?_⟩
  · have a1 : ContMDiffAt (𝓘(ℝ, F.Npar o₀ × F.𝔡.E).prod 𝓘(ℝ, E2)) 𝓘(ℝ, α.X.nodes → ℂ) ∞
        (fun z : (F.Npar o₀ × F.𝔡.E) × α.X.S => C z.1) (0, p₀) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, F.Npar o₀ × F.𝔡.E)) (0, p₀) hC.contDiffAt.contMDiffAt contMDiffAt_fst
    have a2 : ContMDiffAt (𝓘(ℝ, F.Npar o₀ × F.𝔡.E).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
        (fun z : (F.Npar o₀ × F.𝔡.E) × α.X.S => B.sec h1 (F.𝒟.proj (F.c κ o₀) z.2)) (0, p₀) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (0, p₀)
        (g := fun p => B.sec h1 (F.𝒟.proj (F.c κ o₀) p)) (f := Prod.snd) hsec contMDiffAt_snd
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, α.X.nodes → ℂ).prod 𝓘(ℝ, E2)) (0, p₀)
      (g := fun q : (α.X.nodes → ℂ) × α.X.S => T.Φ q.1 q.2)
      (T.smooth _ (by change C 0 ∈ T.V; rw [hC0]; exact T.mem) _) (a1.prodMk a2)
  · change T.Φ (C 0) (B.sec h1 (F.𝒟.proj (F.c κ o₀) p₀)) ∉ nodalPts α.X
    rw [hsec0, hC0, T.base]
    intro hs'
    have h3 : F.𝒟.proj (F.c κ o₀) p₀ = F.𝒟.proj (F.c κ o₀) s := h2.symm.trans (frozenBase_q hs o₀ h1)
    have h4 : s ∈ F.𝒟.dom (F.c κ o₀) := inner_dom_subset (hs o₀) h1
    have h5 := (proj_nodal_eq_iff (y := ⟨s, hs'⟩) ((nodal_mem_dom_iff ⟨s, hs'⟩).1 h4) hp).1 h3.symm
    exact hn (h5 ▸ hs')
  · have h3 : ∀ᶠ p in 𝓝 p₀, ∀ c : PlumbingPar α.X, c.1 ∈ T.V → B.IsFrozen c →
        T.Φ c.1 (B.sec h1 (F.𝒟.proj (F.c κ o₀) p)) ∈ B.𝒟.dom c ∧
          B.𝒟.proj c (T.Φ c.1 (B.sec h1 (F.𝒟.proj (F.c κ o₀) p))) = thaw T c (F.𝒟.proj (F.c κ o₀) p) :=
      hpr.continuousAt.eventually (by rw [← h2]; exact eventually_thaw_sec T h1)
    filter_upwards [(continuousAt_fst (p := (F.frozenZero o₀, p₀))).eventually (eventually_shift_mem hs o₀),
      (continuousAt_snd (p := (F.frozenZero o₀, p₀))).eventually h3] with z h4 h5
    obtain ⟨h6, h7⟩ := h5 _ h4 (gpar_isFrozen hs o₀ z.1)
    beta_reduce
    rw [hCt z.1]
    refine ⟨inner_dom_subset (hs (shift z.1)) h6, ?_⟩
    exact (innerMap_proj (hs (shift z.1)) h6).symm.trans (congrArg (innerMap F.𝒟 twoScale (F.c κ (shift z.1))) h7)

/-- **The frozen family at `o₀`.** -/
def frozenFamily : F.FrozenFamily κ o₀ where
  k := frozenJ hs o₀
  k_zero := frozenJ_zero hs o₀
  smooth := (eventually_smoothJ_frozenJ hs o₀).self_of_nhds
  f := frozenMap hs o₀
  iso := (eventually_shift_mem hs o₀).mono fun _ ht => exists_iso_frozenMap hs o₀ ht
  core t _ hp := frozenMap_core hs o₀ t hp
  f_zero _ hp := frozenMap_zero hs o₀ hp
  coreSmooth := coreSmoothAt_frozenMap hs o₀

end LocalFamily

end GWMemoir.General
