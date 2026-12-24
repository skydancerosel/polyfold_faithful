import GWMemoir.General.JFamilyComplexGauge

/-!
# Fields of endomorphisms along the fibres of the tangent bundle

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.1–§4.2 and Appendix 5.11.

Let `C(q, w) : T_qQ → T_qQ` be linear maps which depend smoothly on `(q, w) ∈ TQ`.  For a map `u`, sections `k`, `η` along `u` and a
form `ξ` along `u` the variation of `C(u, k) ∘ ξ` in the direction of `η` is `(D_w C(u, k) η) ∘ ξ`.  It contains no derivative of `η`.
Therefore it has the class of `η` if `k` and `ξ` are smooth.

## Main results

* `IsSmoothField Ω C`: `C` is smooth on the open set `Ω ⊆ TQ`; `IsSmoothField.hasFDerivAt`: the derivative along the fibre;
* **`IsSmoothField.isBundleMap`**: `C(u, k)` is of the class of `u` and `k`;
* **`IsSmoothField.formClass_deriv`**: the class of the forms `(D_w C(u, k) η) ∘ ξ`, for a surface without nodes;
* `transField`: the endomorphisms `Γ_J⁻¹ ∘ A ∘ Γ_{J'}` for a field `A` of isomorphisms from `J'` to `J`; `isSmoothField_transField`,
  `transField_comm`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold

noncomputable section

namespace GWMemoir.General

open HolAtlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **The field `C(q, w) : T_qQ → T_qQ` is smooth** at the points of `Ω ⊆ TQ`. -/
def IsSmoothField (Ω : Set (TangentBundle 𝓘(ℝ, E) Q)) (C : TangentBundle 𝓘(ℝ, E) Q → E →L[ℝ] E) : Prop :=
  IsOpen Ω ∧ ∀ x ∈ Ω, ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞
    (inTC (fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) (fun x => x.proj) C x) x

/-- The field in a chart. -/
def chartField (ψ : OpenPartialHomeomorph Q E) (C : TangentBundle 𝓘(ℝ, E) Q → E →L[ℝ] E) (p : E × E) : E →L[ℝ] E :=
  (rd ψ (ψ.symm p.1)).comp ((C ⟨ψ.symm p.1, dchartSymm ψ p.1 p.2⟩).comp (rdInv ψ (ψ.symm p.1)))

/-- The derivative of the field along the fibre. -/
def fibreDeriv (C : TangentBundle 𝓘(ℝ, E) Q → E →L[ℝ] E) (q : Q) (w : E) : E →L[ℝ] E →L[ℝ] E :=
  fderiv ℝ (fun w : E => C ⟨q, w⟩) w

namespace IsSmoothField

variable {Ω : Set (TangentBundle 𝓘(ℝ, E) Q)} {C : TangentBundle 𝓘(ℝ, E) Q → E →L[ℝ] E} (h : IsSmoothField Ω C)
  {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {q : Q} (hq : q ∈ ψ.source) {w : E}

include hψ hq in
omit h in
lemma chartField_apply (w v : E) : chartField ψ C (ψ q, rd ψ q w) (rd ψ q v) = rd ψ q (C ⟨q, w⟩ v) := by
  have h1 := (tangentChart ψ hψ).left_inv (x := (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q)) hq
  change (⟨ψ.symm (ψ q), dchartSymm ψ (ψ q) (rd ψ q w)⟩ : TangentBundle 𝓘(ℝ, E) Q) = ⟨q, w⟩ at h1
  simp only [chartField]
  rw [h1, ψ.left_inv hq]
  simp only [ContinuousLinearMap.comp_apply]
  rw [rdInv_rd hψ hq]

include h hψ hq in
lemma contDiffAt_chartField (hw : (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ Ω) :
    ∀ᶠ p in 𝓝 ((ψ q, rd ψ q w) : E × E), ContDiffAt ℝ ∞ (chartField ψ C) p := by
  set T := tangentChart ψ hψ
  have h1 : T.symm (ψ q, rd ψ q w) = ⟨q, w⟩ := T.left_inv (x := (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q)) hq
  have ht : (ψ q, rd ψ q w) ∈ T.target := ⟨ψ.map_source hq, mem_univ _⟩
  filter_upwards [T.open_target.mem_nhds ht, (T.continuousAt_symm ht).preimage_mem_nhds (by rw [h1]; exact h.1.mem_nhds hw)]
    with p hp hp'
  have h2 := contMDiffAt_read (f := fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) (g := fun x => x.proj) (φ := C)
    contMDiff_proj.contMDiffAt contMDiff_proj.contMDiffAt (h.2 _ hp') hψ hψ (ψ.map_target hp.1) (ψ.map_target hp.1)
  exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp p h2
    ((contMDiffOn_tangentChart_symm hψ).contMDiffAt (T.open_target.mem_nhds hp)))

include h hψ hq in
private lemma hasFDerivAt_aux (hw : (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ Ω) :
    ∃ B : E →L[ℝ] E →L[ℝ] E, HasFDerivAt (fun w : E => C ⟨q, w⟩) B w ∧
      ∀ η v, rd ψ q (B η v) = fderiv ℝ (chartField ψ C) (ψ q, rd ψ q w) (0, rd ψ q η) (rd ψ q v) := by
  have h1 := ((h.contDiffAt_chartField hψ hq hw).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  let i : E →L[ℝ] E := rd ψ q
  let i' : E →L[ℝ] E := rdInv ψ q
  have h2 : HasFDerivAt (fun w : E => ((ψ q, i w) : E × E)) ((0 : E →L[ℝ] E).prod i) w :=
    (hasFDerivAt_const (ψ q) w).prodMk i.hasFDerivAt
  have h3 := HasFDerivAt.comp w (g := chartField ψ C) (f := fun w : E => ((ψ q, i w) : E × E)) h1 h2
  let Φ : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
    (ContinuousLinearMap.compL ℝ E E E i').comp ((ContinuousLinearMap.compL ℝ E E E).flip i)
  have h4 := Φ.hasFDerivAt.comp w h3
  have e : (fun w : E => C ⟨q, w⟩) = Φ ∘ chartField ψ C ∘ fun w : E => ((ψ q, i w) : E × E) := by
    funext w; ext v
    change C ⟨q, w⟩ v = rdInv ψ q (chartField ψ C (ψ q, rd ψ q w) (rd ψ q v))
    rw [chartField_apply hψ hq, rdInv_rd hψ hq]
  rw [e]
  refine ⟨_, h4, fun η v => ?_⟩
  exact rd_rdInv hψ hq _

include h in
/-- The derivative along the fibre. -/
theorem hasFDerivAt (hw : (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ Ω) :
    HasFDerivAt (fun w : E => C ⟨q, w⟩) (fibreDeriv C q w) w := by
  obtain ⟨B, h1, -⟩ := h.hasFDerivAt_aux (chartAt_mem q) (mem_chart_source E q) hw
  rw [fibreDeriv, h1.fderiv]; exact h1

include h hψ hq in
/-- The derivative along the fibre in a chart. -/
theorem rd_fibreDeriv (hw : (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ Ω) (η v : E) : rd ψ q (fibreDeriv C q w η v) =
    fderiv ℝ (chartField ψ C) (ψ q, rd ψ q w) (0, rd ψ q η) (rd ψ q v) := by
  obtain ⟨B, h1, h2⟩ := h.hasFDerivAt_aux hψ hq hw
  rw [fibreDeriv, h1.fderiv]; exact h2 η v

/-! ## Along a map -/

variable {n : ℕ} {X : NodalSurface n} {u : X.S → Q} {m : ℕ} {δ : ℝ} {k η : Section E X} {ξ : Form E X}

include h in
/-- **`C(u, k)` is of the class of `u` and `k`.** -/
theorem isBundleMap (hm : 3 ≤ m) (hu : MapClass (E := E) m 0 u) (hk : SecClass m 0 u k) (hO : ∀ y, vecAt u k y ∈ Ω) :
    IsBundleMap m u u fun y => C (vecAt u k y) := fun y => by
  refine ⟨_, chartAt_mem (u y), _, chartAt_mem (u y), mem_chart_source E _, mem_chart_source E _,
    ptClass_comp_vecAt hm hu hk (F := fun x : TangentBundle 𝓘(ℝ, E) Q => (rd (chartAt E (u y)) x.proj).comp
      ((C x).comp (rdInv (chartAt E (u y)) x.proj))) ?_⟩
  filter_upwards [(continuous_proj'.continuousAt (x := (vecAt u k y : TangentBundle 𝓘(ℝ, E) Q))).eventually_mem
      ((chartAt E (u y)).open_source.mem_nhds (mem_chart_source E _)), h.1.mem_nhds (hO y)] with x a b
  exact contMDiffAt_read (f := fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) (g := fun x => x.proj)
    (φ := C) contMDiff_proj.contMDiffAt contMDiff_proj.contMDiffAt (h.2 x b) (chartAt_mem _) (chartAt_mem _) a a

include h in
/-- The reading of `(D_w C(u, k) η) ∘ ξ`. -/
theorem sobInvHloc_deriv (hm : 3 ≤ m) (hu : MapClass (E := E) m 0 u) (hk : SecClass m 0 u k)
    (hO : ∀ y, vecAt u k y ∈ Ω) (hη : SecClass m 0 u η) {y : X.S} (hy : y ∉ nodalPts X) {κ : OpenPartialHomeomorph X.S ℂ}
    (h3 : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (h4 : u y ∈ ψ.source) (h5 : SobInvHloc m (formRead u κ ψ ξ) y) :
    SobInvHloc m (formRead u κ ψ fun y => (fibreDeriv C (u y) (k y) (η y)).comp (ξ y)) y := by
  have a1 := (hu.read hm h3 h4).off hy
  have a2 := (hk.read hm hu h3 h4).off hy
  have a3 := (hη.read hm hu h3 h4).off hy
  have a4 := LocClass.pair (LocClass.pair a1 a2) (LocClass.pair a3 h5)
  have h6 := h.contDiffAt_chartField h3 h4 (hO y)
  refine LocClass.congr (LocClass.comp hm a4 (T := fun p : (E × E) × E × E =>
    fderiv ℝ (chartField ψ C) p.1 (0, p.2.1) p.2.2) ?_) ?_
  · have h7 : ∀ᶠ p in 𝓝 ((ψ (u y), rd ψ (u y) (k y)) : E × E), ContDiffAt ℝ ∞ (fderiv ℝ (chartField ψ C)) p :=
      h6.mono fun p hp => hp.fderiv_right (m := ∞) (by simp)
    filter_upwards [(continuous_fst.tendsto _).eventually h7] with p hp
    exact ((hp.comp p contDiffAt_fst).clm_apply (contDiffAt_const.prodMk (contDiffAt_fst.comp p contDiffAt_snd))).clm_apply
      (contDiffAt_snd.comp p contDiffAt_snd)
  · filter_upwards [eventually_source hu.continuous h4] with z hz
    exact (h.rd_fibreDeriv h3 hz (hO z) _ _).symm

include h in
/-- **The class of `(D_w C(u, k) η) ∘ ξ`**: it contains no derivative of `η`.  Here for the sum of two such forms. -/
theorem formClass_deriv [hN : IsEmpty X.nodes] {C' : TangentBundle 𝓘(ℝ, E) Q → E →L[ℝ] E} (h' : IsSmoothField Ω C')
    {η' : Section E X} (hm : 3 ≤ m) {δ' : ℝ} (hu : MapClass (E := E) m 0 u)
    (hk : SecClass m 0 u k) (hO : ∀ y, vecAt u k y ∈ Ω) (hη : SecClass m 0 u η) (hη' : SecClass m 0 u η')
    (hξ : FormClass u m δ ξ) : FormClass u m δ' ((fun y => (fibreDeriv C (u y) (k y) (η y)).comp (ξ y)) +
      fun y => (fibreDeriv C' (u y) (k y) (η' y)).comp (ξ y)) := by
  have hnn : ∀ y, y ∉ nodalPts X := by rintro y ⟨e, he, -⟩; exact hN.false ⟨e, he⟩
  refine ⟨fun y hy => ?_, fun y hy => (hnn y hy).elim⟩
  obtain ⟨κ, h1, h2, ψ, h3, h4, h5⟩ := hξ.1 y hy
  exact ⟨κ, h1, h2, ψ, h3, h4, LocClass.congr (LocClass.add (h.sobInvHloc_deriv hm hu hk hO hη hy h3 h4 h5)
    (h'.sobInvHloc_deriv hm hu hk hO hη' hy h3 h4 h5)) (Eventually.of_forall fun z => (formRead_add κ ψ _ _ z).symm)⟩

end IsSmoothField

/-! ## The endomorphisms `Γ_J⁻¹ ∘ A ∘ Γ_{J'}` -/

section Trans

variable {J' J : AlmostComplexStructure E Q} (A : ComplexIso J' J) (L : LocalAddition E Q)

/-- **The endomorphism `Γ_J(exp_q w, q)⁻¹ ∘ A(exp_q w) ∘ Γ_{J'}(exp_q w, q)`** of `T_qQ`. -/
def transField (x : TangentBundle 𝓘(ℝ, E) Q) : E →L[ℝ] E :=
  (Ring.inverse (L.transport J x.proj x.2)).comp ((A.map (L.ex x)).comp (L.transport J' x.proj x.2))

theorem isSmoothField_transField : IsSmoothField (transportUnits L J) (transField A L) := by
  refine ⟨isOpen_transportUnits L J, fun x₀ hx₀ => ?_⟩
  have hex := contMDiffAt_ex_of_mem L hx₀.1
  have hpr := continuous_proj'.continuousAt (x := x₀)
  have h1 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞ (inTC L.ex L.ex (fun x => A.map (L.ex x)) x₀) x₀ :=
    (A.smooth_map (L.ex x₀)).comp x₀ hex
  have h4 := contMDiffAt_inTC_comp hpr hex.continuousAt hex.continuousAt (contMDiffAt_transport L J' hx₀.1) h1
  exact contMDiffAt_inTC_comp hpr hex.continuousAt hpr h4 (contMDiffAt_transport_inverse L J hx₀)

/-- The field composed with `J`. -/
theorem isSmoothField_J_transField : IsSmoothField (transportUnits L J) fun x => (J.J x.proj).comp (transField A L x) := by
  refine ⟨isOpen_transportUnits L J, fun x₀ hx₀ => ?_⟩
  have hpr := continuous_proj'.continuousAt (x := x₀)
  exact contMDiffAt_inTC_comp hpr hpr hpr ((isSmoothField_transField A L).2 x₀ hx₀)
    ((J.smooth x₀.proj).comp x₀ contMDiff_proj.contMDiffAt)

/-- The derivative of `J ∘ C` along the fibre. -/
theorem fibreDeriv_J_transField {q : Q} {w : E} (hw : (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ transportUnits L J) (η v : E) :
    fibreDeriv (fun x => (J.J x.proj).comp (transField A L x)) q w η v = J.J q (fibreDeriv (transField A L) q w η v) := by
  have h1 := (isSmoothField_transField A L).hasFDerivAt hw
  let Φ : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.compL ℝ E E E (J.J q)
  have h2 := Φ.hasFDerivAt.comp w h1
  exact congrArg (fun B : E →L[ℝ] E →L[ℝ] E => B η v) h2.fderiv

variable {A L}

/-- `C J' = J C`. -/
theorem transField_comm {x : TangentBundle 𝓘(ℝ, E) Q} (hx : x ∈ transportUnits L J) (v : E) :
    transField A L x (J'.J x.proj v) = J.J x.proj (transField A L x v) := by
  have a1 : ∀ v, Ring.inverse (L.transport J x.proj x.2) (L.transport J x.proj x.2 v) = v := fun v =>
    congrArg (fun S : E →L[ℝ] E => S v) (Ring.inverse_mul_cancel _ hx.2)
  have a2 : ∀ v, L.transport J x.proj x.2 (Ring.inverse (L.transport J x.proj x.2) v) = v := fun v =>
    congrArg (fun S : E →L[ℝ] E => S v) (Ring.mul_inverse_cancel _ hx.2)
  have a3 : ∀ (J : AlmostComplexStructure E Q) v, L.transport J x.proj x.2 (J.J x.proj v) = J.J (L.ex x) (L.transport J x.proj x.2 v) :=
    fun J v => congrArg (fun S : E →L[ℝ] E => S v) (L.transport_comp_J J x.proj x.2)
  change Ring.inverse (L.transport J x.proj x.2) (A.map (L.ex x) (L.transport J' x.proj x.2 (J'.J x.proj v))) =
    J.J x.proj (Ring.inverse (L.transport J x.proj x.2) (A.map (L.ex x) (L.transport J' x.proj x.2 v)))
  rw [a3, A.comm, ← a1 (J.J x.proj _), a3, a2]

end Trans

end GWMemoir.General
