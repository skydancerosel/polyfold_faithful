import SFT.Filler.TubeMaps

/-!
# The Cauchy–Riemann operator of maps into `ℝ × Q` near a periodic orbit, and (0,1)-forms

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), 3.7.1 (the fibres are (0,1)-forms with values in `(T(ℝ × Q), J̃)`); *Lectures on Polyfolds and Symplectic
Field Theory* (arXiv 1808.07147), Section 18.

* `IsForm01 J q θ`: `θ ∘ i = -J̃(q) ∘ θ`; `form01 J q η`: the (0,1)-form with `∂_s ↦ η`; `IsForm01.eq_form01`.
* **`dbarJ J w`** `= ½(dw + J̃(w) ∘ dw ∘ i)`, for a map `w` from `ℝ²` to `ℝ × Q`; `isForm01_dbarJ`.
* `dPhi c q = id × dΦ(q)`; `dPhi_bijective`.
* `readPQ`, `readNQ`, `readGlQ`: the maps of an element of `Y_D(ℝ × Q)` in the coordinates of the half-cylinders and of `Z_a`.
* **`dbar_eq`**: `½(∂_s W + 𝐉 ∂_t W) = (id × dΦ)(∂̄_J̃ w (∂_s))` for `W = (id × Φ) ∘ w`, `w` with values in `ℝ × O`; the differentiability of `w` follows from that of `W`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck SFT.Fredholm

noncomputable section

namespace SFT.Filler

open PointedDisk DiskPair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n n' N : ℕ}

/-! ## 1. (0,1)-forms -/

section Forms

/-- The complex structure `i` of `ℝ²`: `∂_s ↦ ∂_t`, `∂_t ↦ -∂_s`. -/
def rotI : ℝ × ℝ →L[ℝ] ℝ × ℝ := (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

@[simp] lemma rotI_apply (v : ℝ × ℝ) : rotI v = (-v.2, v.1) := rfl

variable {H : StableHamiltonian E Q n'} (J : H.CompatibleJ)

/-- **`θ` is a (0,1)-form at `q`**: `θ ∘ i = -J̃(q) ∘ θ`. -/
def IsForm01 (q : Q) (θ : ℝ × ℝ →L[ℝ] ℝ × E) : Prop := ∀ v, θ (rotI v) = -J.Jtilde q (θ v)

/-- The (0,1)-form with the value `η` on `∂_s`. -/
def form01 (q : Q) (η : ℝ × E) : ℝ × ℝ →L[ℝ] ℝ × E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight η - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (J.Jtilde q η)

lemma form01_apply (q : Q) (η : ℝ × E) (v : ℝ × ℝ) : form01 J q η v = v.1 • η - v.2 • J.Jtilde q η := rfl

@[simp] lemma form01_ds (q : Q) (η : ℝ × E) : form01 J q η (1, 0) = η := by simp [form01_apply]

lemma isForm01_form01 (q : Q) (η : ℝ × E) : IsForm01 J q (form01 J q η) := fun v => by
  rw [form01_apply, form01_apply, map_sub, map_smul, map_smul, J.Jtilde_Jtilde, rotI_apply]
  simp only [neg_smul, smul_neg]; abel

variable {J}

/-- A (0,1)-form is determined by its value on `∂_s`. -/
lemma IsForm01.eq_form01 {q : Q} {θ : ℝ × ℝ →L[ℝ] ℝ × E} (h : IsForm01 J q θ) : θ = form01 J q (θ (1, 0)) := by
  have h1 : θ (0, 1) = -J.Jtilde q (θ (1, 0)) := by simpa using h (1, 0)
  refine ContinuousLinearMap.ext fun v => ?_
  have h2 : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [h2, map_add, map_smul, map_smul, h1]
  rw [form01_apply, smul_neg, sub_eq_add_neg]

variable (J)

/-- The differential of a map from `ℝ²` to `ℝ × Q`. -/
def dMap (w : ℝ × ℝ → ℝ × Q) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × E :=
  (fderiv ℝ (fun z => (w z).1) z).prod (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun z => (w z).2) z)

/-- **The Cauchy–Riemann operator** `∂̄_J̃ w = ½(dw + J̃(w) ∘ dw ∘ i)`. -/
def dbarJ (w : ℝ × ℝ → ℝ × Q) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × E :=
  (1 / 2 : ℝ) • (dMap w z + (J.Jtilde (w z).2).comp ((dMap w z).comp rotI))

lemma dbarJ_apply (w : ℝ × ℝ → ℝ × Q) (z v : ℝ × ℝ) :
    dbarJ J w z v = (1 / 2 : ℝ) • (dMap w z v + J.Jtilde (w z).2 (dMap w z (rotI v))) := rfl

/-- `∂̄_J̃ w` is a (0,1)-form along `w`. -/
theorem isForm01_dbarJ (w : ℝ × ℝ → ℝ × Q) (z : ℝ × ℝ) : IsForm01 J (w z).2 (dbarJ J w z) := fun v => by
  have h : rotI (rotI v) = -v := Prod.ext rfl rfl
  rw [dbarJ_apply, dbarJ_apply, h, map_smul, map_add, J.Jtilde_Jtilde, map_neg, map_neg, ← smul_neg]
  congr 1; abel

/-- **`∂̄_J̃ w = 0`** if and only if `dw ∘ i = J̃(w) ∘ dw`. -/
theorem dbarJ_eq_zero_iff (w : ℝ × ℝ → ℝ × Q) (z : ℝ × ℝ) : dbarJ J w z = 0 ↔ ∀ v, dMap w z (rotI v) = J.Jtilde (w z).2 (dMap w z v) := by
  constructor
  · intro h v
    have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × E => J.Jtilde (w z).2 (L v)) h
    simp only [dbarJ_apply, map_smul, map_add, J.Jtilde_Jtilde, zero_apply, map_zero] at h1
    have h2 := (smul_eq_zero.1 h1).resolve_left (by norm_num)
    exact (add_neg_eq_zero.1 h2).symm
  · intro h
    refine ContinuousLinearMap.ext fun v => ?_
    rw [dbarJ_apply, h v, J.Jtilde_Jtilde, add_neg_cancel, smul_zero]; rfl

end Forms

/-! ## 2. The identification of the fibres -/

section Ident

variable {γ : EmbeddedLoop E Q} (c : OrbitChart E (γ.1 : S1 → Q) (Fin n)) {φ : Q → RN N}

/-- `id × dΦ(q) : ℝ × T_qQ → ℝ × ℝⁿ`. -/
def dPhi (q : Q) : ℝ × E →L[ℝ] SFT.Orbit.Tgt (Fin n) :=
  (ContinuousLinearMap.fst ℝ ℝ E).prod ((show E →L[ℝ] (Fin n → ℝ) from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) c.Φ q).comp (ContinuousLinearMap.snd ℝ ℝ E))

lemma dPhi_apply (q : Q) (v : ℝ × E) : dPhi c q v = (v.1, (show E →L[ℝ] (Fin n → ℝ) from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) c.Φ q) v.2) := rfl

variable {c}

/-- **`id × dΦ` is an isomorphism over `O`.** -/
theorem dPhi_bijective (hφ : IsProperEmbedding E φ) (T : TubeData c φ) (hn : n = finrank ℝ E) {q : Q} (hq : q ∈ T.O) : Bijective (dPhi c q) := by
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] (Fin n → ℝ), L = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) c.Φ q := ⟨_, rfl⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) c.Φ q L := by
    rw [hL]; exact ((c.smooth.contMDiffAt (c.isOpen.mem_nhds (T.subset hq))).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : Differentiable ℝ fun v : Fin n → ℝ => T.g (toRN n v) := (T.smooth_g.comp (toRN n).contDiff).differentiable (by simp)
  have h3 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, RN N) φ q ((fderiv ℝ (fun v : Fin n → ℝ => T.g (toRN n v)) (c.Φ q)).comp L) := by
    refine (HasMFDerivAt.comp q (h2 _).hasFDerivAt.hasMFDerivAt h1).congr_of_eventuallyEq ?_
    filter_upwards [T.isOpen.mem_nhds hq] with p hp using (T.g_eq p hp).symm
  have hinj : Injective L := by
    have h4 := hφ.injective_mfderiv q
    rw [h3.mfderiv] at h4
    exact Injective.of_comp h4
  have hbij : Bijective L := ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) (by simp [hn])).1 hinj⟩
  have e : ∀ v, dPhi c q v = (v.1, L v.2) := fun v => by rw [hL]; rfl
  refine ⟨fun v v' h => ?_, fun v => ?_⟩
  · rw [e, e] at h
    exact Prod.ext (Prod.mk.inj h).1 (hbij.1 (Prod.mk.inj h).2)
  · obtain ⟨x, hx⟩ := hbij.2 v.2
    exact ⟨(v.1, x), by rw [e, hx]⟩

variable {H : StableHamiltonian E Q n'} {J : H.CompatibleJ} {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)}

/-- **The operators for `J̃` and for `𝐉` correspond to each other**: if `W = (id × Φ) ∘ w` near `z`, with `w` in `ℝ × O`, and `W` is differentiable at `z`, then the
second component of `w` is differentiable at `z`, and `½(∂_s W + 𝐉 ∂_t W)(z) = (id × dΦ)(∂̄_J̃ w(z)(∂_s))`. -/
theorem dbar_eq (hφ : IsProperEmbedding E φ) (T : TubeData c φ) (hE : c.Extends J A) {W : ℝ × ℝ → SFT.Orbit.Tgt (Fin n)} {w : ℝ × ℝ → ℝ × Q} {z : ℝ × ℝ}
    (h : ∀ᶠ z' in 𝓝 z, (w z').2 ∈ T.O ∧ W z' = ((w z').1, c.Φ (w z').2)) (hW : DifferentiableAt ℝ W z) :
    (DifferentiableAt ℝ (fun z => (w z).1) z ∧ MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun z => (w z).2) z) ∧
      SFT.Orbit.dbarAt A W z = dPhi c (w z).2 (dbarJ J w z (1, 0)) := by
  have hb : DifferentiableAt ℝ (fun z => (w z).1) z := (differentiableAt_fst.comp z hW).congr_of_eventuallyEq (h.mono fun z' hz' => by
    change (w z').1 = (W z').1
    rw [hz'.2])
  have : Nonempty Q := ⟨γ.1 0⟩
  obtain ⟨V, π, hV, hV1, hπ, hπs⟩ := exists_open_retraction hφ
  have hq : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun z => (w z).2) z := by
    have h2 : Differentiable ℝ fun v : Fin n → ℝ => T.g (toRN n v) := (T.smooth_g.comp (toRN n).contDiff).differentiable (by simp)
    have h3 : DifferentiableAt ℝ (fun z => T.g (toRN n (W z).2)) z := (h2 _).comp z (differentiableAt_snd.comp z hW)
    have h4 : T.g (toRN n (W z).2) = φ (w z).2 := by rw [h.self_of_nhds.2]; exact T.g_eq _ h.self_of_nhds.1
    have h5 : MDifferentiableAt 𝓘(ℝ, RN N) 𝓘(ℝ, E) π (T.g (toRN n (W z).2)) := by
      rw [h4]; exact (hπs.contMDiffAt (hV.mem_nhds (hV1 _))).mdifferentiableAt (by simp)
    refine (MDifferentiableAt.comp z h5 h3.mdifferentiableAt).congr_of_eventuallyEq (h.mono fun z' hz' => ?_)
    change (w z').2 = π (T.g (toRN n (W z').2))
    rw [hz'.2]
    exact ((congrArg π (T.g_eq _ hz'.1)).trans (hπ _)).symm
  refine ⟨⟨hb, hq⟩, ?_⟩
  have h6 : W =ᶠ[𝓝 z] fun z => ((w z).1, c.Φ (w z).2) := h.mono fun z' hz' => hz'.2
  have h7 := dbarAt_comp (J := J) (A := A) (c := c) hE hb hq (T.subset h.self_of_nhds.1) _ _ _ rfl rfl rfl
  have h8 : SFT.Orbit.dbarAt A W z = SFT.Orbit.dbarAt A (fun z => ((w z).1, c.Φ (w z).2)) z := by
    rw [SFT.Orbit.dbarAt, SFT.Orbit.dbarAt, h6.fderiv_eq, h6.eq_of_nhds]
  rw [h8, h7, dbarJ_apply, map_smul, map_add]
  have h9 : rotI ((1, 0) : ℝ × ℝ) = (0, 1) := by simp
  rw [h9]
  rfl

/-- `w = (b, q)` is differentiable at `z`. -/
def DiffQ (w : ℝ × ℝ → ℝ × Q) (z : ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ (fun z => (w z).1) z ∧ MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun z => (w z).2) z

/-- The preceding theorem almost everywhere on `I × S¹`, for the values `v` of a section. -/
theorem ae_dbar_iff (hφ : IsProperEmbedding E φ) (T : TubeData c φ) (hE : c.Extends J A) {I : Set ℝ} (hI : IsOpen I)
    {W : ℝ × ℝ → SFT.Orbit.Tgt (Fin n)} {w : ℝ × ℝ → ℝ × Q} (h : ∀ z : ℝ × ℝ, z.1 ∈ I → (w z).2 ∈ T.O ∧ W z = ((w z).1, c.Φ (w z).2)) (v : ℝ × ℝ → SFT.Orbit.Tgt (Fin n)) :
    (∀ᵐ z ∂cyl, z.1 ∈ I → DifferentiableAt ℝ W z ∧ v z = SFT.Orbit.dbarAt A W z) ↔
      ∀ᵐ z ∂cyl, z.1 ∈ I → DiffQ (E := E) w z ∧ v z = dPhi c (w z).2 (dbarJ J w z (1, 0)) := by
  have h' : ∀ z : ℝ × ℝ, z.1 ∈ I → ∀ᶠ z' in 𝓝 z, (w z').2 ∈ T.O ∧ W z' = ((w z').1, c.Φ (w z').2) := fun z hz =>
    Filter.mem_of_superset ((hI.preimage continuous_fst).mem_nhds hz) fun z' hz' => h z' hz'
  refine eventually_congr (.of_forall fun z => forall_congr' fun hz => ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩)
  · obtain ⟨h1, h2⟩ := dbar_eq hφ T hE (h' z hz) a
    exact ⟨h1, b.trans h2⟩
  · have h3 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) c.Φ (w z).2 :=
      (c.smooth.contMDiffAt (c.isOpen.mem_nhds (T.subset (h z hz).1))).mdifferentiableAt (by simp)
    have h4 : DifferentiableAt ℝ (fun z => c.Φ (w z).2) z := (MDifferentiableAt.comp z h3 a.2).differentiableAt
    have h5 : DifferentiableAt ℝ W z := (a.1.prodMk h4).congr_of_eventuallyEq ((h' z hz).mono fun z' hz' => hz'.2)
    exact ⟨h5, b.trans (dbar_eq hφ T hE (h' z hz) h5).2.symm⟩

end Ident

/-! ## 3. The curves of the elements of `Y_D(ℝ × Q, γ̄)` -/

section Read

variable {D : DiskPair} {o : WeightedOrbit 𝓘(ℝ, E) Q} [Nonempty Q] (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

open Classical in
/-- The map `w : Z_a → ℝ × Q` of a point `(r, (a, w))`, `r > 0`, with an arbitrary value outside `Z_a`. -/
def mapQ (y : YQ D o) : D.X.Pt × D.Y.Pt → ℝ × Q :=
  Sum.elim (fun _ _ => (0, Classical.arbitrary Q)) (fun z p => if h : p ∈ Z z.2.1.1 then z.2.1.2 ⟨p, h⟩ else (0, Classical.arbitrary Q)) y

/-- **The curve of a point of `Y_D(ℝ × Q)` with `r > 0`**, in the coordinates `(s, t)`, `0 ≤ s ≤ R`, of `Z_a`. -/
def readQ (y : YQ D o) (z : ℝ × ℝ) : ℝ × Q :=
  if h : 0 ≤ z.1 ∧ z.1 ≤ expProfile (aQ y).abs then mapQ y (zPt x₀ y₀ (aQ y) (⟨z.1, h.1⟩, (z.2 : S1)) h.2) else (0, Classical.arbitrary Q)

omit [T2Space Q] in
/-- A map on the punctured lower disk in the coordinates `σ⁺`, `s ≥ 0`. -/
def readPQ (f : D.X.Punct → ℝ × Q) (z : ℝ × ℝ) : ℝ × Q := if h : 0 ≤ z.1 then f (sigmaP x₀ (⟨z.1, h⟩, (z.2 : S1))) else (0, Classical.arbitrary Q)

/-- A map on the punctured upper disk in the coordinates `σ⁻`, `s ≤ 0`. -/
def readNQ (f : D.Y.Punct → ℝ × Q) (z : ℝ × ℝ) : ℝ × Q := if h : z.1 ≤ 0 then f (sigmaN y₀ (⟨z.1, h⟩, (z.2 : S1))) else (0, Classical.arbitrary Q)

end Read

section Rep

variable {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) {c : OrbitChart E (γ.1 : S1 → Q) (Fin n)} (hi : Injective (c.Φ ∘ γ.1)) {δ : ℕ → ℝ}
  (h0 : 0 < δ 0) (hmono : StrictMono δ) {φ : Q → RN N} (hφ : IsProperEmbedding E φ) (T : TubeData c φ) [Nonempty Q]
  {H : StableHamiltonian E Q n'} (J : H.CompatibleJ) {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)}
  {D : DiskPair} {β : ℝ → ℝ} (hβ : IsCutoff β) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

/-- `push` in the coordinates of `Z_a`. -/
lemma readY_push {y : YQ D (P.weighted h0 hmono)} (hy : y ∈ valQ T.O) (hr : 0 < (rQ y : ℝ)) (z : ℝ × ℝ) (hz : z.1 ∈ Ioo 0 (expProfile (aQ y).abs)) :
    (readQ x₀ y₀ y z).2 ∈ T.O ∧ readY hβ x₀ y₀ (T.push hγ hi h0 hmono hφ hβ y) z = ((readQ x₀ y₀ y z).1, c.Φ (readQ x₀ y₀ y z).2) := by
  induction y using YQ.ind with
  | h0 u => exact absurd hr (lt_irrefl _)
  | h1 v =>
    have hm := OrbitMap.zPt_mem_Z x₀ y₀ v.2.2.1 (⟨z.1, hz.1.le⟩, (z.2 : S1)) hz.2.le
    have e1 : readQ x₀ y₀ (YQ.glued v) z = v.2.1.2 ⟨_, hm⟩ := (dif_pos ⟨hz.1.le, hz.2.le⟩).trans (dif_pos hm)
    have h1 : (v.2.1.2 ⟨_, hm⟩).2 ∈ T.O := hy ⟨_, hm⟩
    rw [e1]
    refine ⟨h1, (dif_pos ⟨hz.1.le, hz.2.le⟩).trans ?_⟩
    have e2 : XDot.map hβ ((T.mapF hγ hi h0 hmono hφ).mapXDot hβ (embX hφ hβ v.2)) (zPt x₀ y₀ v.2.1.1 (⟨z.1, hz.1.le⟩, (z.2 : S1)) hz.2.le) =
        tmap T.f (tmap φ (v.2.1.2 ⟨_, hm⟩)) :=
      (OrbitMap.map_mapXDot hβ _ (embX hφ hβ v.2) hm).trans (congrArg (tmap T.f) (map_embX hφ hβ v.2 ⟨_, hm⟩))
    refine (congrArg toT e2).trans (Prod.ext rfl (funext fun i => ?_))
    change T.f (φ (v.2.1.2 ⟨_, hm⟩).2) i = c.Φ (v.2.1.2 ⟨_, hm⟩).2 i
    rw [T.f_eq _ h1]; rfl

/-- **`ξ` represents `∂̄_J̃` of the curve of `y`**: for `r(y) > 0`, `⊕̂_a ξ = (id × dΦ)(∂̄_J̃ w (∂_s))` almost everywhere on `Z_a`, `w` the curve of `y`; for a broken curve `u` the
same holds for the two maps of `u`. -/
structure IsCRQ (c : OrbitChart E (γ.1 : S1 → Q) (Fin n)) (y : YQ D (P.weighted h0 hmono)) (ξ : (pairSc 2 δ h0.le hmono (Option (Fin n))) 0) : Prop where
  rho : rhoOp 2 δ h0.le hmono hβ (GluePar.coord x₀ y₀ (aQ y)) 0 ξ = ξ
  glued : 0 < (rQ y : ℝ) → ∀ᵐ z ∂cyl, z.1 ∈ Ioo 0 (glLength (GluePar.coord x₀ y₀ (aQ y))) → DiffQ (E := E) (readQ x₀ y₀ y) z ∧
    (SFT.Orbit.modZ 2 δ h0.le hmono (glLength (GluePar.coord x₀ y₀ (aQ y)))).vfn (SFT.Orbit.glueZ 2 δ h0.le hmono hβ
      (glLength (GluePar.coord x₀ y₀ (aQ y))) (glTwist (GluePar.coord x₀ y₀ (aQ y))) 0 ξ) z =
        dPhi c (readQ x₀ y₀ y z).2 (dbarJ J (readQ x₀ y₀ y) z (1, 0))
  node : ∀ u, y = YQ.node u →
    (∀ᵐ z ∂cyl, z.1 ∈ Ioi (0 : ℝ) → DiffQ (E := E) (readPQ x₀ u.1.1) z ∧
      (SFT.Orbit.modP 2 δ h0.le hmono).vfn (m := 0) ξ.1 z = dPhi c (readPQ x₀ u.1.1 z).2 (dbarJ J (readPQ x₀ u.1.1) z (1, 0))) ∧
    ∀ᵐ z ∂cyl, z.1 ∈ Iio (0 : ℝ) → DiffQ (E := E) (readNQ y₀ u.1.2.2) z ∧
      (SFT.Orbit.modN 2 δ h0.le hmono).vfn (m := 0) ξ.2 z = dPhi c (readNQ y₀ u.1.2.2 z).2 (dbarJ J (readNQ y₀ u.1.2.2) z (1, 0))

variable {J}

/-- **The two operators correspond to each other** under `push`, on the maps with values in `ℝ × O`. -/
theorem isCR_push_iff (hE : c.Extends J A) {y : YQ D (P.weighted h0 hmono)} (hy : y ∈ valQ T.O) (ξ : (pairSc 2 δ h0.le hmono (Option (Fin n))) 0) :
    IsCR hβ x₀ y₀ A (T.push hγ hi h0 hmono hφ hβ y) ξ ↔ IsCRQ h0 hmono J hβ x₀ y₀ c y ξ := by
  have ea := T.aBarY_push hγ hi h0 hmono hφ hβ y
  have er := T.rBarY_push hγ hi h0 hmono hφ hβ y
  have key : ∀ (b : D.GluePar), b = aQ y → 0 < (rQ y : ℝ) →
      ((∀ᵐ z ∂cyl, z.1 ∈ Ioo 0 (glLength (GluePar.coord x₀ y₀ b)) → DifferentiableAt ℝ (readY hβ x₀ y₀ (T.push hγ hi h0 hmono hφ hβ y)) z ∧
        (SFT.Orbit.modZ 2 δ h0.le hmono (glLength (GluePar.coord x₀ y₀ b))).vfn (SFT.Orbit.glueZ 2 δ h0.le hmono hβ
          (glLength (GluePar.coord x₀ y₀ b)) (glTwist (GluePar.coord x₀ y₀ b)) 0 ξ) z = SFT.Orbit.dbarAt A (readY hβ x₀ y₀ (T.push hγ hi h0 hmono hφ hβ y)) z) ↔
      ∀ᵐ z ∂cyl, z.1 ∈ Ioo 0 (glLength (GluePar.coord x₀ y₀ (aQ y))) → DiffQ (E := E) (readQ x₀ y₀ y) z ∧
        (SFT.Orbit.modZ 2 δ h0.le hmono (glLength (GluePar.coord x₀ y₀ (aQ y)))).vfn (SFT.Orbit.glueZ 2 δ h0.le hmono hβ
          (glLength (GluePar.coord x₀ y₀ (aQ y))) (glTwist (GluePar.coord x₀ y₀ (aQ y))) 0 ξ) z =
            dPhi c (readQ x₀ y₀ y z).2 (dbarJ J (readQ x₀ y₀ y) z (1, 0))) := by
    rintro b rfl hr
    exact ae_dbar_iff hφ T hE isOpen_Ioo (fun z hz => readY_push hγ hi h0 hmono hφ T hβ x₀ y₀ hy hr z (by rwa [glLength_coord] at hz)) _
  have kP : ∀ u, y = YQ.node u → ∀ z : ℝ × ℝ, z.1 ∈ Ioi (0 : ℝ) → (readPQ x₀ u.1.1 z).2 ∈ T.O ∧
      readP x₀ (((T.mapF hγ hi h0 hmono hφ).mapZD D (embZ hφ u)).1.1) z = ((readPQ x₀ u.1.1 z).1, c.Φ (readPQ x₀ u.1.1 z).2) := by
    rintro u rfl z hz
    have e1 : readPQ x₀ u.1.1 z = u.1.1 (sigmaP x₀ (⟨z.1, (mem_Ioi.1 hz).le⟩, (z.2 : S1))) := dif_pos (mem_Ioi.1 hz).le
    have h1 := hy.1 (sigmaP x₀ (⟨z.1, (mem_Ioi.1 hz).le⟩, (z.2 : S1)))
    rw [e1]
    refine ⟨h1, (dif_pos (mem_Ioi.1 hz).le).trans (Prod.ext rfl (funext fun i => ?_))⟩
    exact congrFun (congrArg (fun v : RN n => (v : Fin n → ℝ)) (T.f_eq _ h1)) i
  have kN : ∀ u, y = YQ.node u → ∀ z : ℝ × ℝ, z.1 ∈ Iio (0 : ℝ) → (readNQ y₀ u.1.2.2 z).2 ∈ T.O ∧
      readN y₀ (((T.mapF hγ hi h0 hmono hφ).mapZD D (embZ hφ u)).1.2.2) z = ((readNQ y₀ u.1.2.2 z).1, c.Φ (readNQ y₀ u.1.2.2 z).2) := by
    rintro u rfl z hz
    have e1 : readNQ y₀ u.1.2.2 z = u.1.2.2 (sigmaN y₀ (⟨z.1, (mem_Iio.1 hz).le⟩, (z.2 : S1))) := dif_pos (mem_Iio.1 hz).le
    have h1 := hy.2 (sigmaN y₀ (⟨z.1, (mem_Iio.1 hz).le⟩, (z.2 : S1)))
    rw [e1]
    refine ⟨h1, (dif_pos (mem_Iio.1 hz).le).trans (Prod.ext rfl (funext fun i => ?_))⟩
    exact congrFun (congrArg (fun v : RN n => (v : Fin n → ℝ)) (T.f_eq _ h1)) i
  constructor
  · intro h
    refine ⟨by rw [← ea]; exact h.rho, fun hr => (key _ ea hr).1 (h.glued (by rw [er]; exact hr)), fun u hu => ?_⟩
    have h1 := h.node ((T.mapF hγ hi h0 hmono hφ).mapZD D (embZ hφ u)) (by rw [hu]; rfl)
    exact ⟨(ae_dbar_iff hφ T hE isOpen_Ioi (kP u hu) _).1 h1.1, (ae_dbar_iff hφ T hE isOpen_Iio (kN u hu) _).1 h1.2⟩
  · intro h
    refine ⟨by rw [ea]; exact h.rho, fun hr => (key _ ea (by rwa [er] at hr)).2 (h.glued (by rwa [er] at hr)), fun u' hu' => ?_⟩
    induction y using YQ.ind with
    | h1 v => exact absurd hu'.symm (YD.node_ne_glued hβ _ _)
    | h0 u =>
      obtain rfl := YD.node_injective hβ hu'
      have h1 := h.node u rfl
      exact ⟨(ae_dbar_iff hφ T hE isOpen_Ioi (kP u rfl) _).2 h1.1, (ae_dbar_iff hφ T hE isOpen_Iio (kN u rfl) _).2 h1.2⟩

/-- **The curve of `y` is `J̃`-holomorphic**: `∂̄_J̃ w = 0` almost everywhere on `Z_a` for `r(y) > 0`, and for both maps of a broken curve. -/
structure IsHolQ {o : WeightedOrbit 𝓘(ℝ, E) Q} (J : H.CompatibleJ) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (y : YQ D o) : Prop where
  glued : 0 < (rQ y : ℝ) → ∀ᵐ z ∂cyl, z.1 ∈ Ioo 0 (glLength (GluePar.coord x₀ y₀ (aQ y))) → DiffQ (E := E) (readQ x₀ y₀ y) z ∧ dbarJ J (readQ x₀ y₀ y) z = 0
  node : ∀ u, y = YQ.node u →
    (∀ᵐ z ∂cyl, z.1 ∈ Ioi (0 : ℝ) → DiffQ (E := E) (readPQ x₀ u.1.1) z ∧ dbarJ J (readPQ x₀ u.1.1) z = 0) ∧
    ∀ᵐ z ∂cyl, z.1 ∈ Iio (0 : ℝ) → DiffQ (E := E) (readNQ y₀ u.1.2.2) z ∧ dbarJ J (readNQ y₀ u.1.2.2) z = 0

/-- The values of the zero section and of `∂̄_J̃ w`. -/
lemma ae_zero_iff (hφ : IsProperEmbedding E φ) (T : TubeData c φ) (hn : n = finrank ℝ E) {I : Set ℝ} {w : ℝ × ℝ → ℝ × Q} (h : ∀ z : ℝ × ℝ, z.1 ∈ I → (w z).2 ∈ T.O)
    {v : ℝ × ℝ → SFT.Orbit.Tgt (Fin n)} (hv : ∀ᵐ z ∂cyl, z.1 ∈ I → v z = 0) :
    (∀ᵐ z ∂cyl, z.1 ∈ I → DiffQ (E := E) w z ∧ v z = dPhi c (w z).2 (dbarJ J w z (1, 0))) ↔ ∀ᵐ z ∂cyl, z.1 ∈ I → DiffQ (E := E) w z ∧ dbarJ J w z = 0 := by
  refine eventually_congr (hv.mono fun z e => forall_congr' fun hz => and_congr_right fun _ => ?_)
  rw [e hz]
  constructor
  · intro h1
    have h2 : dbarJ J w z (1, 0) = 0 := (dPhi_bijective hφ T hn (h z hz)).1 (h1.symm.trans (map_zero _).symm)
    rw [(isForm01_dbarJ J w z).eq_form01, h2]
    refine ContinuousLinearMap.ext fun v => ?_
    rw [form01_apply, map_zero, smul_zero, smul_zero, sub_zero]; rfl
  · intro h1
    rw [h1]; exact (map_zero _).symm

/-- The values of the curve of `y ∈ valQ O` lie in `ℝ × O`. -/
lemma readQ_mem {o : WeightedOrbit 𝓘(ℝ, E) Q} {O : Set Q} {y : YQ D o} (hy : y ∈ valQ O) (hr : 0 < (rQ y : ℝ)) (z : ℝ × ℝ) (hz : z.1 ∈ Ioo 0 (expProfile (aQ y).abs)) :
    (readQ x₀ y₀ y z).2 ∈ O := by
  induction y using YQ.ind with
  | h0 u => exact absurd hr (lt_irrefl _)
  | h1 v =>
    have hm := OrbitMap.zPt_mem_Z x₀ y₀ v.2.2.1 (⟨z.1, hz.1.le⟩, (z.2 : S1)) hz.2.le
    have e1 : readQ x₀ y₀ (YQ.glued v) z = v.2.1.2 ⟨_, hm⟩ := (dif_pos ⟨hz.1.le, hz.2.le⟩).trans (dif_pos hm)
    rw [e1]; exact hy ⟨_, hm⟩

lemma readPQ_mem {o : WeightedOrbit 𝓘(ℝ, E) Q} {O : Set Q} {u : ZQ D o} (hy : YQ.node u ∈ valQ O) (z : ℝ × ℝ) (hz : z.1 ∈ Ioi (0 : ℝ)) : (readPQ x₀ u.1.1 z).2 ∈ O := by
  have e1 : readPQ x₀ u.1.1 z = u.1.1 (sigmaP x₀ (⟨z.1, (mem_Ioi.1 hz).le⟩, (z.2 : S1))) := dif_pos (mem_Ioi.1 hz).le
  rw [e1]; exact hy.1 _

lemma readNQ_mem {o : WeightedOrbit 𝓘(ℝ, E) Q} {O : Set Q} {u : ZQ D o} (hy : YQ.node u ∈ valQ O) (z : ℝ × ℝ) (hz : z.1 ∈ Iio (0 : ℝ)) : (readNQ y₀ u.1.2.2 z).2 ∈ O := by
  have e1 : readNQ y₀ u.1.2.2 z = u.1.2.2 (sigmaN y₀ (⟨z.1, (mem_Iio.1 hz).le⟩, (z.2 : S1))) := dif_pos (mem_Iio.1 hz).le
  rw [e1]; exact hy.2 _

/-- **`0` represents `∂̄_J̃` of the curve of `y`** if and only if this curve is `J̃`-holomorphic. -/
theorem isCRQ_zero_iff (hφ : IsProperEmbedding E φ) (T : TubeData c φ) (hn : n = finrank ℝ E) {y : YQ D (P.weighted h0 hmono)} (hy : y ∈ valQ T.O) :
    IsCRQ h0 hmono J hβ x₀ y₀ c y 0 ↔ IsHolQ J x₀ y₀ y := by
  have k1 := fun hr => ae_zero_iff (J := J) hφ T hn (I := Ioo 0 (glLength (GluePar.coord x₀ y₀ (aQ y)))) (w := readQ x₀ y₀ y)
    (fun z hz => readQ_mem x₀ y₀ hy hr z (by rwa [glLength_coord] at hz))
    (v := (SFT.Orbit.modZ 2 δ h0.le hmono (glLength (GluePar.coord x₀ y₀ (aQ y)))).vfn (SFT.Orbit.glueZ 2 δ h0.le hmono hβ
      (glLength (GluePar.coord x₀ y₀ (aQ y))) (glTwist (GluePar.coord x₀ y₀ (aQ y))) 0 (0 : (pairSc 2 δ h0.le hmono (Option (Fin n))) 0)))
    (by rw [map_zero]; exact SFT.Orbit.SobModel.vfn_zero _ 0)
  have k2 := fun (u : ZQ D (P.weighted h0 hmono)) (hu : y = YQ.node u) => ae_zero_iff (J := J) hφ T hn (I := Ioi 0) (w := readPQ x₀ u.1.1)
    (readPQ_mem x₀ (hu ▸ hy : YQ.node u ∈ valQ T.O)) (v := (SFT.Orbit.modP 2 δ h0.le hmono).vfn (m := 0) (0 : (pairSc 2 δ h0.le hmono (Option (Fin n))) 0).1)
    (SFT.Orbit.SobModel.vfn_zero _ 0)
  have k3 := fun (u : ZQ D (P.weighted h0 hmono)) (hu : y = YQ.node u) => ae_zero_iff (J := J) hφ T hn (I := Iio 0) (w := readNQ y₀ u.1.2.2)
    (readNQ_mem y₀ (hu ▸ hy : YQ.node u ∈ valQ T.O)) (v := (SFT.Orbit.modN 2 δ h0.le hmono).vfn (m := 0) (0 : (pairSc 2 δ h0.le hmono (Option (Fin n))) 0).2)
    (SFT.Orbit.SobModel.vfn_zero _ 0)
  exact ⟨fun h => ⟨fun hr => (k1 hr).1 (h.glued hr), fun u hu => ⟨(k2 u hu).1 (h.node u hu).1, (k3 u hu).1 (h.node u hu).2⟩⟩,
    fun h => ⟨map_zero _, fun hr => (k1 hr).2 (h.glued hr), fun u hu => ⟨(k2 u hu).2 (h.node u hu).1, (k3 u hu).2 (h.node u hu).2⟩⟩⟩

/-! ## 4. The elements of the fibres as (0,1)-forms -/

/-- **`θ` is the field of (0,1)-forms along `w` given by the values `v`** on `I × S¹`: `θ_z` is a (0,1)-form at `w(z)`, and `v(z) = (id × dΦ)(θ_z(∂_s))`. -/
def FormOf (c : OrbitChart E (γ.1 : S1 → Q) (Fin n)) (J : H.CompatibleJ) (I : Set ℝ) (w : ℝ × ℝ → ℝ × Q) (v : ℝ × ℝ → SFT.Orbit.Tgt (Fin n))
    (θ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × E) : Prop :=
  ∀ᵐ z ∂cyl, z.1 ∈ I → IsForm01 J (w z).2 (θ z) ∧ v z = dPhi c (w z).2 (θ z (1, 0))

/-- Every `v` is given by a field of (0,1)-forms along `w`, if `w` has values in `ℝ × O`. -/
theorem exists_formOf (hφ : IsProperEmbedding E φ) (T : TubeData c φ) (hn : n = finrank ℝ E) {I : Set ℝ} {w : ℝ × ℝ → ℝ × Q} (h : ∀ z : ℝ × ℝ, z.1 ∈ I → (w z).2 ∈ T.O)
    (v : ℝ × ℝ → SFT.Orbit.Tgt (Fin n)) : ∃ θ, FormOf c J I w v θ := by
  classical
  refine ⟨fun z => if hz : z.1 ∈ I then form01 J (w z).2 ((dPhi_bijective hφ T hn (h z hz)).2 (v z)).choose else 0, .of_forall fun z hz => ?_⟩
  beta_reduce
  rw [dif_pos hz]
  refine ⟨isForm01_form01 J _ _, ?_⟩
  rw [form01_ds]; exact ((dPhi_bijective hφ T hn (h z hz)).2 (v z)).choose_spec.symm

/-- The field is unique almost everywhere. -/
theorem FormOf.unique (hφ : IsProperEmbedding E φ) (T : TubeData c φ) (hn : n = finrank ℝ E) {I : Set ℝ} {w : ℝ × ℝ → ℝ × Q} (h : ∀ z : ℝ × ℝ, z.1 ∈ I → (w z).2 ∈ T.O)
    {v : ℝ × ℝ → SFT.Orbit.Tgt (Fin n)} {θ θ' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × E} (h1 : FormOf c J I w v θ) (h2 : FormOf c J I w v θ') : ∀ᵐ z ∂cyl, z.1 ∈ I → θ z = θ' z := by
  filter_upwards [h1, h2] with z e e' hz
  rw [(e hz).1.eq_form01, (e' hz).1.eq_form01, (dPhi_bijective hφ T hn (h z hz)).1 ((e hz).2.symm.trans (e' hz).2)]

/-- `v` is determined by the field. -/
theorem FormOf.values_unique {I : Set ℝ} {w : ℝ × ℝ → ℝ × Q} {v v' : ℝ × ℝ → SFT.Orbit.Tgt (Fin n)} {θ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × E}
    (h1 : FormOf c J I w v θ) (h2 : FormOf c J I w v' θ) : ∀ᵐ z ∂cyl, z.1 ∈ I → v z = v' z := by
  filter_upwards [h1, h2] with z e e' hz using (e hz).2.trans (e' hz).2.symm

end Rep

end SFT.Filler
