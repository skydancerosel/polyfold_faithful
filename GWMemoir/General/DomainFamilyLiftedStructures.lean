import GWMemoir.General.DomainFamilyThaw

/-!
# Structures lifted from the frozen surface

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, pp. 19–20: the partial Kodaira differential.

A structure on a surface can be pulled back by a local diffeomorphism on an open set, and extended by a given
structure.  For the frozen surface `Y ≅ (S_{c₀}, k₀)` a structure on `Y` which is the one of `Y` near the frozen
necks lifts to a structure on `S`, equal to `k₀` on the frozen discs.

## Main results

* `smoothFamilyAt_of_intertwines`: smoothness of a family of fields, tested by local diffeomorphisms.
* **`exists_pulledStructure`**.
* `FrozenBase.NeckSet`: open sets which contain the frozen necks; **`FrozenBase.liftStr`**: the lifted structure,
  `intertwines_q_liftStr`, `liftStr_agreesOn`, `liftStr_base`, **`smoothJ_liftStr`**, **`exists_iso_liftStr`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure

section Pull

variable {M N : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
  [TopologicalSpace N] [ChartedSpace E2 N] [IsManifold 𝓘(ℝ, E2) ∞ N]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `A` is the field `κ` in the coordinates `θ`, at `y`. -/
def Conjugates (A : N → E2 →L[ℝ] E2) (κ : M → E2 →L[ℝ] E2) (θ : N → M) (y : N) : Prop :=
  ∃ T : E2 →L[ℝ] E2, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) θ y T ∧ ∀ v, T (A y v) = κ (θ y) (T v)

/-- The equation in charts. -/
lemma Conjugates.read {A : N → E2 →L[ℝ] E2} {κ : M → E2 →L[ℝ] E2} {θ : N → M}
    {ψ : OpenPartialHomeomorph N E2} {φ : OpenPartialHomeomorph M E2} (hψ : SmoothChart ψ)
    (hφ : SmoothChart φ) {z : E2} (hz : z ∈ ψ.target) (hz' : θ (ψ.symm z) ∈ φ.source)
    (h : Conjugates A κ θ (ψ.symm z)) :
    (fderiv ℝ (fun z => φ (θ (ψ.symm z))) z).comp (readE ψ A z) =
      (readE φ κ (φ (θ (ψ.symm z)))).comp (fderiv ℝ (fun z => φ (θ (ψ.symm z))) z) := by
  obtain ⟨T, h1, h2⟩ := h
  have hy := ψ.map_target hz
  have h3 := hψ.hasMFDerivAt_symm hy
  rw [ψ.right_inv hz] at h3
  have h4 : HasFDerivAt (fun z => φ (θ (ψ.symm z)))
      ((dc φ (θ (ψ.symm z))).comp (T.comp (dci ψ (ψ.symm z)))) z :=
    hasMFDerivAt_iff_hasFDerivAt.1 ((hφ.hasMFDerivAt hz').comp z (h1.comp z h3))
  rw [h4.fderiv]
  ext1 v
  simp only [ContinuousLinearMap.comp_apply]
  rw [readE_apply hz', hφ.dci_dc hz', ← h2, readE]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hψ.dci_dc hy]

/-- **Smooth families of fields**, tested by local diffeomorphisms. -/
theorem smoothFamilyAt_of_intertwines {A : W → N → E2 →L[ℝ] E2} {κ : W → M → E2 →L[ℝ] E2} {w₀ : W}
    (hκ : SmoothFamilyAt κ w₀) {y₀ : N} {θ : N → M} (hθ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ θ y₀)
    (hi : Immersive θ y₀) (he : ∀ᶠ z in 𝓝 (w₀, y₀), Conjugates (A z.1) (κ z.1) θ z.2) :
    ContDiffAt ℝ ∞ (fun p : W × E2 => readE (chartAt E2 y₀) (A p.1) p.2) (w₀, chartAt E2 y₀ y₀) := by
  obtain ⟨T, hT, hT'⟩ := hi
  have hy₀ := mem_chart_source E2 y₀
  have hθ' : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : W × N => θ z.2) (w₀, y₀) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (w₀, y₀) hθ contMDiffAt_snd
  have hr := contDiffAt_read_pullback hθ'
  have hd : ContDiffAt ℝ ∞ (fun q : W × E2 =>
      fderiv ℝ (fun z => chartAt E2 (θ y₀) (θ ((chartAt E2 y₀).symm z))) q.2) (w₀, chartAt E2 y₀ y₀) :=
    ContDiffAt.fderiv (m := ∞) (n := ∞) (f := fun (_ : W × E2) (z : E2) =>
      chartAt E2 (θ y₀) (θ ((chartAt E2 y₀).symm z))) (g := Prod.snd)
      (ContDiffAt.comp (((w₀, chartAt E2 y₀ y₀), chartAt E2 y₀ y₀) : (W × E2) × E2)
        (g := fun q : W × E2 => chartAt E2 (θ y₀) (θ ((chartAt E2 y₀).symm q.2)))
        (f := fun r : (W × E2) × E2 => (r.1.1, r.2)) hr (by fun_prop)) contDiffAt_snd (by simp)
  have hinv := isInvertible_read hT hT'
  have h1 : ContDiffAt ℝ ∞ (fun q : W × E2 => (fderiv ℝ (fun z =>
      chartAt E2 (θ y₀) (θ ((chartAt E2 y₀).symm z))) q.2).inverse) (w₀, chartAt E2 y₀ y₀) := by
    obtain ⟨e, he⟩ := hinv
    have h2 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (e : E2 →L[ℝ] E2) := contDiffAt_map_inverse e
    exact ContDiffAt.comp (w₀, chartAt E2 y₀ y₀) (g := ContinuousLinearMap.inverse) (by rw [← he]; exact h2) hd
  have hκ' := smoothFamilyAt_iff_chartAt.1 hκ (θ y₀)
  have h3 : ContDiffAt ℝ ∞ (fun q : W × E2 => readE (chartAt E2 (θ y₀)) (κ q.1)
      (chartAt E2 (θ y₀) (θ ((chartAt E2 y₀).symm q.2)))) (w₀, chartAt E2 y₀ y₀) :=
    ContDiffAt.comp (w₀, chartAt E2 y₀ y₀)
      (g := fun p : W × E2 => readE (chartAt E2 (θ y₀)) (κ p.1) p.2)
      (f := fun q : W × E2 => (q.1, chartAt E2 (θ y₀) (θ ((chartAt E2 y₀).symm q.2))))
      (by simpa only [(chartAt E2 y₀).left_inv hy₀] using hκ') (contDiffAt_fst.prodMk hr)
  refine (h1.clm_comp (h3.clm_comp hd)).congr_of_eventuallyEq ?_
  have hi' : ∀ᶠ q in 𝓝 (w₀, chartAt E2 y₀ y₀),
      (fderiv ℝ (fun z => chartAt E2 (θ y₀) (θ ((chartAt E2 y₀).symm z))) q.2).IsInvertible :=
    hd.continuousAt.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hinv)
  filter_upwards [hi', (continuousAt_snd (p := (w₀, chartAt E2 y₀ y₀))).eventually
    ((chartAt E2 y₀).open_target.mem_nhds ((chartAt E2 y₀).map_source hy₀)),
    (tendsto_symm_family w₀ y₀).eventually (hθ'.continuousAt.eventually
      ((chartAt E2 (θ y₀)).open_source.mem_nhds (mem_chart_source E2 _))),
    (tendsto_symm_family w₀ y₀).eventually he] with q a1 a2 a3 a4
  exact eq_inverse_comp a1 (a4.read (smoothChart_chartAt y₀) (smoothChart_chartAt _) a2 a3)

/-- **Pulling back a structure** by a local diffeomorphism on an open set `U`; outside of `U` the structure is a
given one. -/
theorem exists_pulledStructure {θ : N → M} {U : Set N} (hU : IsOpen U)
    (hs : ∀ p ∈ U, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ θ p) (hi : ∀ p ∈ U, Immersive θ p)
    (j₀ : AlmostComplexStructure E2 N) (κ : AlmostComplexStructure E2 M)
    (hout : ∀ p ∉ U, ∀ᶠ p' in 𝓝 p, p' ∈ U → Intertwines j₀ κ θ p') :
    ∃ K : AlmostComplexStructure E2 N, (∀ p ∈ U, Intertwines K κ θ p) ∧ ∀ p ∉ U, K.J p = j₀.J p := by
  classical
  have h0 : ∀ p ∈ U, ∃ e : E2 ≃L[ℝ] E2, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) θ p (e : E2 →L[ℝ] E2) := fun p hp => by
    obtain ⟨T, h1, h2⟩ := hi p hp
    exact ⟨(LinearEquiv.ofInjectiveEndo (T : E2 →ₗ[ℝ] E2) h2).toContinuousLinearEquiv, h1⟩
  choose! e he using h0
  let B : N → E2 →L[ℝ] E2 := fun p => if p ∈ U then
    ((e p).symm : E2 →L[ℝ] E2).comp ((κ.J (θ p)).comp (e p : E2 →L[ℝ] E2)) else j₀.J p
  have h1 : ∀ p ∈ U, B p = ((e p).symm : E2 →L[ℝ] E2).comp ((κ.J (θ p)).comp (e p : E2 →L[ℝ] E2)) :=
    fun p hp => if_pos hp
  have h2 : ∀ p ∉ U, B p = j₀.J p := fun p hp => if_neg hp
  have h3 : ∀ p ∈ U, Conjugates B κ.J θ p := fun p hp => ⟨_, he p hp, fun v => by
    rw [h1 p hp]; exact (e p).apply_symm_apply _⟩
  have h4 : ∀ p ∈ U, Intertwines j₀ κ θ p → B p = j₀.J p := fun p hp ⟨T, a1, a2⟩ => by
    have a3 : T = (e p : E2 →L[ℝ] E2) := hasMFDerivAt_unique a1 (he p hp)
    rw [h1 p hp]
    ext1 v
    change (e p).symm (κ.J (θ p) (e p v)) = _
    rw [ContinuousLinearEquiv.symm_apply_eq]
    have a4 := a2 v
    rw [a3] at a4
    exact a4.symm
  have h5 : SmoothField B := by
    refine smoothField_iff_chartAt.2 fun p => ?_
    by_cases hp : p ∈ U
    · have h6 := smoothFamilyAt_of_intertwines (W := ℝ) (w₀ := 0) (A := fun _ => B)
        (smoothFamilyAt_const (smoothField_J κ) 0) (hs p hp) (hi p hp)
        ((continuousAt_snd (p := ((0 : ℝ), p))).eventually (eventually_of_mem (hU.mem_nhds hp) h3))
      exact ContDiffAt.comp (chartAt E2 p p) (g := fun q : ℝ × E2 => readE (chartAt E2 p) B q.2)
        (f := fun z => ((0 : ℝ), z)) h6 (by fun_prop)
    · refine (smoothField_iff_chartAt.1 (smoothField_J j₀) p).congr_of_eventuallyEq
        (readE_congr _ (mem_chart_source E2 p) ?_)
      filter_upwards [hout p hp] with x hx
      by_cases hxU : x ∈ U
      · exact h4 x hxU (hx hxU)
      · exact h2 x hxU
  refine ⟨⟨B, fun p => ?_, h5⟩, fun p hp => h3 p hp, h2⟩
  by_cases hp : p ∈ U
  · ext1 v
    rw [h1 p hp]
    change (e p).symm (κ.J (θ p) (e p ((e p).symm (κ.J (θ p) (e p v))))) = -v
    rw [(e p).apply_symm_apply]
    have a1 : κ.J (θ p) (κ.J (θ p) (e p v)) = -e p v := congrArg (fun T : E2 →L[ℝ] E2 => T (e p v)) (κ.sq (θ p))
    rw [a1, map_neg, (e p).symm_apply_apply]
  · rw [h2 p hp]; exact j₀.sq p

end Pull

/-! ### The frozen surface -/

namespace FrozenBase

variable {m : ℕ} {X Y : NodalSurface m} {B : FrozenBase X Y} {p : X.S}

lemma immersive_q (hp : p ∈ B.𝒟.dom B.c₀) : Immersive B.q p :=
  Immersive.comp (χ := B.ψ.φ) (θ := B.𝒟.proj B.c₀) (immersive_diffeo _) (immersive_proj hp)

/-- The projection is holomorphic. -/
lemma intertwines_q (hp : p ∈ B.𝒟.dom B.c₀) : Intertwines B.k₀ Y.j B.q p := by
  refine Intertwines.comp (κ := gluedJ (c := B.c₀) B.agrees) (χ := B.ψ.φ) ?_ (intertwines_proj B.agrees hp)
  exact ⟨mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) B.ψ.φ _, (B.ψ.φ.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt,
    fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (B.ψ.holo _)⟩

variable (B) in
/-- Open sets of `Y` which contain the frozen necks. -/
structure NeckSet (O : Set Y.S) : Prop where
  isOpen : IsOpen O
  mem : ∀ x, B.c₀.at' x ≠ 0 → ∀ p ∈ B.𝒟.dom B.c₀, p ∈ B.𝒟.cdisk x 1 → B.q p ∈ O

variable {O : Set Y.S} (hO : B.NeckSet O) {J : AlmostComplexStructure E2 Y.S} (hJ : ∀ y ∈ O, J.J y = Y.j.J y)

include hO in
/-- Near a point of a frozen disc the points of `S°` lie over `O`. -/
lemma eventually_neckSet (hp : ¬ B.Free p) : ∀ᶠ p' in 𝓝 p, B.Free p' → B.q p' ∈ O := by
  simp only [Free, not_forall, not_not] at hp
  obtain ⟨x, hx, hp⟩ := hp
  by_cases hd : p ∈ B.𝒟.dom B.c₀
  · exact ((contMDiffAt_q hd).continuousAt.eventually (hO.isOpen.mem_nhds (hO.mem x hx p hd hp))).mono fun _ h _ => h
  · obtain ⟨y, hy, hp'⟩ : ∃ y, B.c₀.at' y ≠ 0 ∧ p ∈ B.𝒟.cdisk y ‖B.c₀.at' y‖ := by
      by_contra h
      exact hd fun y hy h' => h ⟨y, hy, h'⟩
    filter_upwards [(SmallDiskStructure.isOpen_disk (𝒟 := B.𝒟) y 1).mem_nhds ⟨hp'.1, hp'.2.trans_lt (B.c₀.norm_lt y)⟩]
      with p' h1 h2
    exact absurd (disk_subset_cdisk _ _ h1) (h2 y hy)

include hO hJ in
lemma exists_liftStr : ∃ K : AlmostComplexStructure E2 X.S, (∀ p, B.Free p → Intertwines K J B.q p) ∧
    ∀ p, ¬ B.Free p → K.J p = B.k₀.J p :=
  exists_pulledStructure (U := {p | B.Free p}) B.isOpen_free (fun _ hp => contMDiffAt_q (Free.mem_dom hp))
    (fun _ hp => immersive_q (Free.mem_dom hp)) B.k₀ J fun _ hp => (eventually_neckSet hO hp).mono fun _ h h' =>
      (intertwines_q (Free.mem_dom h')).congr_target (hJ _ (h h'))

open Classical in
variable (B O) in
/-- **The structure on `S` lifted from a structure on `Y`** which is the one of `Y` on `O`. -/
def liftStr (J : AlmostComplexStructure E2 Y.S) : AlmostComplexStructure E2 X.S :=
  if h : ∃ K : AlmostComplexStructure E2 X.S, (∀ p, B.Free p → Intertwines K J B.q p) ∧
    ∀ p, ¬ B.Free p → K.J p = B.k₀.J p then h.choose else B.k₀

include hO hJ in
lemma liftStr_spec : (∀ p, B.Free p → Intertwines (B.liftStr J) J B.q p) ∧
    ∀ p, ¬ B.Free p → (B.liftStr J).J p = B.k₀.J p := by
  have h := exists_liftStr hO hJ
  rw [liftStr, dif_pos h]; exact h.choose_spec

include hO hJ in
/-- **The projection is holomorphic for the lifted structure.** -/
theorem intertwines_q_liftStr (hp : p ∈ B.𝒟.dom B.c₀) : Intertwines (B.liftStr J) J B.q p := by
  by_cases h : B.Free p
  · exact (liftStr_spec hO hJ).1 p h
  · obtain ⟨T, h1, h2⟩ := intertwines_q hp
    have h3 := h
    simp only [Free, not_forall, not_not] at h3
    obtain ⟨x, hx, h3⟩ := h3
    refine ⟨T, h1, fun v => ?_⟩
    rw [(liftStr_spec hO hJ).2 p h, hJ _ (hO.mem x hx p hp h3)]; exact h2 v

include hO hJ in
/-- Where the structure is the one of `Y`, the lift is `k₀`. -/
lemma liftStr_eq (h : B.Free p → J.J (B.q p) = Y.j.J (B.q p)) : (B.liftStr J).J p = B.k₀.J p := by
  by_cases hp : B.Free p
  · exact (intertwines_q_liftStr hO hJ hp.mem_dom).unique ((intertwines_q hp.mem_dom).congr_target (h hp))
      (immersive_q hp.mem_dom)
  · exact (liftStr_spec hO hJ).2 p hp

include hO hJ in
lemma liftStr_agreesOn (h : B.discs.AgreesOn J) : B.𝒟.AgreesOn (B.liftStr J) := fun x p hp => by
  refine (liftStr_eq hO hJ fun hf => ?_).trans (B.agrees x p hp)
  have hx : B.c₀.at' x = 0 := by_contra fun h0 => hf x h0 hp
  obtain ⟨y, rfl⟩ := exists_eq_up hx
  exact h y _ ((q_mem_discs_cdisk le_rfl hf.mem_dom).2 hp)

include hO in
lemma liftStr_base : B.liftStr Y.j = B.k₀ := acs_ext fun _ => liftStr_eq hO (fun _ _ => rfl) fun _ => rfl

include hO in
/-- **The lifts of a smooth family are a smooth family.** -/
theorem smoothJ_liftStr {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {J : W → AlmostComplexStructure E2 Y.S} {w₀ : W} (h : SmoothJ J w₀) (hJ : ∀ w, ∀ y ∈ O, (J w).J y = Y.j.J y) :
    SmoothJ (fun w => B.liftStr (J w)) w₀ := by
  refine smoothFamilyAt_iff_chartAt.2 fun p => ?_
  by_cases hp : B.Free p
  · exact smoothFamilyAt_of_intertwines (A := fun w => (B.liftStr (J w)).J) h (contMDiffAt_q hp.mem_dom)
      (immersive_q hp.mem_dom) (((continuousAt_snd (p := (w₀, p))).eventually
        (B.isOpen_free.eventually_mem hp)).mono fun z hz => (liftStr_spec hO (hJ z.1)).1 _ hz)
  · refine (smoothFamilyAt_iff_chartAt.1 (smoothFamilyAt_const (smoothField_J B.k₀) w₀) p).congr_of_eventuallyEq ?_
    filter_upwards [(tendsto_symm_family w₀ p).eventually ((continuousAt_snd (p := (w₀, p))).eventually
      (eventually_neckSet hO hp))] with q hq
    have := liftStr_eq hO (hJ q.1) (p := (chartAt E2 p).symm q.2) fun hf => hJ q.1 _ (hq hf)
    simp only [readE, this]

include hO hJ in
/-- **`(Y, J)` is isomorphic to `S_{c₀}` with the lifted structure.** -/
theorem exists_iso_liftStr (h : B.𝒟.AgreesOn (B.liftStr J)) :
    ∃ φ : (withJ Y J).Iso (B.𝒟.glueC B.c₀ (B.liftStr J) h), ∀ y, φ.φ y = B.ψ.φ.symm y := by
  refine ⟨⟨B.ψ.symm.φ, fun y => ?_, B.ψ.symm.marked, B.ψ.symm.nodes⟩, fun _ => rfl⟩
  obtain ⟨p, hp, rfl⟩ := B.exists_q y
  have e := B.sec_q hp
  have h1 : Intertwines J (B.liftStr J) (B.sec hp) (B.q p) := by
    refine Intertwines.cancel (χ := B.q) ?_ (by rw [e]; exact intertwines_q_liftStr hO hJ hp)
      (by rw [e]; exact immersive_q hp) ((contMDiffAt_sec hp).mdifferentiableAt (by simp))
    exact intertwines_id.congr (eventually_q_sec hp)
  have h2 : Intertwines J (gluedJ (c := B.c₀) h) B.ψ.φ.symm (B.q p) := by
    refine (Intertwines.comp (χ := B.𝒟.proj B.c₀) (by rw [e]; exact intertwines_proj h hp) h1).congr ?_
    exact (eventually_sec hp).mono fun y hy => hy.2.symm
  obtain ⟨T, h3, h4⟩ := h2
  have h5 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) B.ψ.φ.symm (B.q p) = T := h3.mfderiv
  change ContinuousLinearMap.comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) B.ψ.φ.symm (B.q p)) _ = ContinuousLinearMap.comp _ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) B.ψ.φ.symm (B.q p))
  rw [h5]
  exact ContinuousLinearMap.ext h4

end FrozenBase

end GWMemoir.General
