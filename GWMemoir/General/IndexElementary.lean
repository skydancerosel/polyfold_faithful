import GWMemoir.General.IndexFrames

/-!
# The index of a holomorphic bundle under an elementary modification

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11): the
step of the index formula in which a frame is multiplied by the matrix `w p + (1 - p)`, where `p` is
an idempotent and `w` the coordinate at a point.

* `FrameSystem.enlarge`, **`FrameSystem.enlarge_index`**: the exceptional set `T` may be enlarged
  without changing the index.
* `FrameSystem.withFrame`: another frame at a point `σ ∈ T`; `FrameSystem.withFrame_congr`: the index
  depends only on its germ up to invertible holomorphic matrices.
* `stepMat κ p`: the matrix `κ p + (1 - p)`.
* **`FrameSystem.index_step`**: replacing the frame `g` at `σ` by `g (w p + (1 - p))` lowers the
  index by the rank of `p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Polyfold

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [CompleteSpace W]

/-! ## 1. Enlarging the exceptional set -/

/-- `η` vanishes on `T`, and it is `(G y) f` with `f` smooth near every `y`, off `T`. -/
def LocalOff (G : X.S → X.S → W →L[ℂ] W) (T : Finset X.S) (η : X.S → W) : Prop :=
  (∀ z ∈ T, η z = 0) ∧ ∀ y, ∃ f : X.S → W, SmoothNear f y ∧ ∀ᶠ z in 𝓝 y, z ∉ T → η z = G y z (f z)

namespace LocalOff

variable {G : X.S → X.S → W →L[ℂ] W} {T T' : Finset X.S} {η η' : X.S → W}

open Classical in
lemma cut (h : LocalOff G T η) (hT : T ⊆ T') :
    LocalOff G T' fun z => if z ∈ T' then 0 else η z := by
  refine ⟨fun z hz => if_pos hz, fun y => ?_⟩
  obtain ⟨f, hf, h1⟩ := h.2 y
  refine ⟨f, hf, ?_⟩
  filter_upwards [h1] with z h2 hz
  rw [if_neg hz, h2 fun h => hz (hT h)]

lemma ext_off (hG : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ T → IsUnit (G y z)) (h : LocalOff G T η)
    (h' : LocalOff G T η') (hT : T ⊆ T') (he : ∀ z ∉ T', η z = η' z) : η = η' := by
  funext z
  by_cases hz' : z ∈ T'
  swap
  · exact he z hz'
  by_cases hz : z ∈ T
  · rw [h.1 z hz, h'.1 z hz]
  obtain ⟨f, hf, h1⟩ := h.2 z
  obtain ⟨f', hf', h1'⟩ := h'.2 z
  have h2 : f z = f' z := by
    refine eq_of_eventually_off (T := T') hf.continuousAt_near hf'.continuousAt_near ?_
    filter_upwards [h1, h1', hG z] with x h3 h4 h5 hx
    have hxT : x ∉ T := fun h => hx (hT h)
    have h6 := he x hx
    rw [h3 hxT, h4 hxT] at h6
    have := congrArg (fun v => Ring.inverse (G z x) v) h6
    beta_reduce at this
    rwa [ringInverse_mul_apply (h5 hxT), ringInverse_mul_apply (h5 hxT)] at this
  rw [h1.self_of_nhds hz, h1'.self_of_nhds hz, h2]

lemma exists_extend (h : LocalOff G T' η') (hT : T ⊆ T') :
    ∃ η, LocalOff G T η ∧ ∀ z ∉ T', η z = η' z := by
  classical
  choose f hf h1 using h.2
  refine ⟨fun z => if z ∈ T' then if z ∈ T then 0 else G z z (f z z) else η' z,
    ⟨fun z hz => ?_, fun y => ⟨f y, hf y, ?_⟩⟩, fun z hz => if_neg hz⟩
  · beta_reduce; rw [if_pos (hT hz), if_pos hz]
  · filter_upwards [h1 y, eventually_notMem_of_ne T' y] with z h2 h3 hz
    by_cases hz' : z ∈ T'
    · have : z = y := by_contra fun h => h3 h hz'
      subst this
      rw [if_pos hz', if_neg hz]
    · rw [if_neg hz', h2 hz']

end LocalOff

namespace FrameSystem

variable (𝔤 : FrameSystem X W)

lemma mem_sec_iff {η : X.S → W} : η ∈ 𝔤.sec ↔ LocalOff 𝔤.g 𝔤.T η := Iff.rfl

lemma mem_frm_iff {η : X.S → W} : η ∈ 𝔤.frm ↔ LocalOff (fun y z => cf y z • 𝔤.g y z) 𝔤.T η := Iff.rfl

lemma unit_cf (y : X.S) : ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → IsUnit (cf y z • 𝔤.g y z) := by
  filter_upwards [𝔤.unit y, eventually_mem_ctr y] with z h1 h2 h3
  exact (h1 h3).smul (Units.mk0 _ (cf_ne_zero h2))

/-- The same frames with a larger exceptional set. -/
def enlarge {T' : Finset X.S} (hT : 𝔤.T ⊆ T') : FrameSystem X W where
  T := T'
  g := 𝔤.g
  unit y := (𝔤.unit y).mono fun _ h hz => h fun h' => hz (hT h')
  hol y := (𝔤.hol y).mono fun _ h hz => h fun h' => hz (hT h')

open Classical in
/-- Restriction to the complement of the larger exceptional set. -/
def cutOff (T' : Finset X.S) : (X.S → W) →ₗ[ℂ] (X.S → W) where
  toFun η z := if z ∈ T' then 0 else η z
  map_add' η η' := by funext z; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c η := by funext z; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

lemma cutOff_of_mem {T' : Finset X.S} {η : X.S → W} {z : X.S} (hz : z ∈ T') : cutOff T' η z = 0 :=
  if_pos hz

lemma cutOff_of_notMem {T' : Finset X.S} {η : X.S → W} {z : X.S} (hz : z ∉ T') :
    cutOff T' η z = η z := if_neg hz

/-- The sections with the larger exceptional set. -/
def enlargeSec {T' : Finset X.S} (hT : 𝔤.T ⊆ T') : 𝔤.sec ≃ₗ[ℂ] (𝔤.enlarge hT).sec :=
  LinearEquiv.ofBijective ((cutOff T').restrict fun η hη => LocalOff.cut (G := 𝔤.g) hη hT :
      𝔤.sec →ₗ[ℂ] (𝔤.enlarge hT).sec) <| by
    constructor
    · intro η η' he
      refine Subtype.ext (LocalOff.ext_off 𝔤.unit η.2 η'.2 hT fun z hz => ?_)
      rw [← cutOff_of_notMem (η := η.1) hz, ← cutOff_of_notMem (η := η'.1) hz]
      exact congrFun (congrArg Subtype.val he) z
    · intro η'
      obtain ⟨η, h1, h2⟩ := LocalOff.exists_extend (T := 𝔤.T) η'.2 hT
      refine ⟨⟨η, h1⟩, Subtype.ext (funext fun z => ?_)⟩
      by_cases hz : z ∈ T'
      · exact (cutOff_of_mem hz).trans (η'.2.1 z hz).symm
      · exact (cutOff_of_notMem hz).trans (h2 z hz)

/-- The forms with the larger exceptional set. -/
def enlargeFrm {T' : Finset X.S} (hT : 𝔤.T ⊆ T') : 𝔤.frm ≃ₗ[ℂ] (𝔤.enlarge hT).frm :=
  LinearEquiv.ofBijective ((cutOff T').restrict fun η hη =>
      LocalOff.cut (G := fun y z => cf y z • 𝔤.g y z) hη hT :
      𝔤.frm →ₗ[ℂ] (𝔤.enlarge hT).frm) <| by
    constructor
    · intro η η' he
      refine Subtype.ext (LocalOff.ext_off 𝔤.unit_cf η.2 η'.2 hT fun z hz => ?_)
      rw [← cutOff_of_notMem (η := η.1) hz, ← cutOff_of_notMem (η := η'.1) hz]
      exact congrFun (congrArg Subtype.val he) z
    · intro η'
      obtain ⟨η, h1, h2⟩ := LocalOff.exists_extend
        (G := fun y z => cf y z • 𝔤.g y z) (T := 𝔤.T) η'.2 hT
      refine ⟨⟨η, h1⟩, Subtype.ext (funext fun z => ?_)⟩
      by_cases hz : z ∈ T'
      · exact (cutOff_of_mem hz).trans (η'.2.1 z hz).symm
      · exact (cutOff_of_notMem hz).trans (h2 z hz)

variable {T' : Finset X.S} (hT : 𝔤.T ⊆ T')

lemma enlargeSec_val (η : 𝔤.sec) : (𝔤.enlargeSec hT η).1 = cutOff T' η.1 := rfl

lemma enlargeFrm_val (θ : 𝔤.frm) : (𝔤.enlargeFrm hT θ).1 = cutOff T' θ.1 := rfl

lemma enlarge_dfun {η : X.S → W} {z : X.S} (hz : z ∉ T') : (𝔤.enlarge hT).dfun η z = 𝔤.dfun η z :=
  (if_neg hz).trans (if_neg fun h => hz (hT h)).symm

lemma enlarge_D (η : 𝔤.sec) : (𝔤.enlarge hT).D (𝔤.enlargeSec hT η) = 𝔤.enlargeFrm hT (𝔤.D η) := by
  refine Subtype.ext (funext fun z => ?_)
  change (𝔤.enlarge hT).dfun (cutOff T' η.1) z = cutOff T' (𝔤.dfun η.1) z
  by_cases hz : z ∈ T'
  · exact (dfun_of_mem hz).trans (cutOff_of_mem hz).symm
  · rw [cutOff_of_notMem hz, ← 𝔤.enlarge_dfun hT hz]
    exact dfun_congr (Eventually.of_forall fun x hx => cutOff_of_notMem hx)

/-- **Enlarging the exceptional set does not change the index.** -/
theorem enlarge_index (h : 𝔤.IsFinite) :
    (𝔤.enlarge hT).IsFinite ∧ (𝔤.enlarge hT).index = 𝔤.index :=
  hasFiniteIndex_conj (𝔤.enlargeSec hT) (𝔤.enlargeFrm hT) (𝔤.enlarge_D hT) h

theorem enlarge_finite_iff : (𝔤.enlarge hT).IsFinite ↔ 𝔤.IsFinite :=
  ⟨fun h => (hasFiniteIndex_conj (𝔤.enlargeSec hT).symm (𝔤.enlargeFrm hT).symm (fun η => by
    rw [LinearEquiv.eq_symm_apply, ← 𝔤.enlarge_D hT, LinearEquiv.apply_symm_apply]) h).1,
    fun h => (𝔤.enlarge_index hT h).1⟩

/-! ## 2. Changing the frame at one point -/

variable {𝔤}

open Classical in
variable (𝔤) in
/-- The system with the frame `q` at the exceptional point `σ`. -/
def withFrame {σ : X.S} (hσ : σ ∈ 𝔤.T) (q : X.S → W →L[ℂ] W)
    (hu : ∀ᶠ z in 𝓝 σ, z ∉ 𝔤.T → IsUnit (q z))
    (hh : ∀ᶠ z in 𝓝 σ, z ∉ 𝔤.T → HolAtW (fun x => Ring.inverse (𝔤.g z x) * q x) z) :
    FrameSystem X W where
  T := 𝔤.T
  g := Function.update 𝔤.g σ q
  unit y := by
    by_cases hy : y = σ
    · subst hy; rwa [update_self]
    · rw [update_of_ne hy]; exact 𝔤.unit y
  hol y := by
    have hne : ∀ z, z ∉ 𝔤.T → z ≠ σ := fun z hz h => hz (h ▸ hσ)
    by_cases hy : y = σ
    · subst hy
      rw [update_self]
      filter_upwards [hh] with z h1 h2
      rw [update_of_ne (hne z h2)]; exact h1 h2
    · rw [update_of_ne hy]
      filter_upwards [𝔤.hol y] with z h1 h2
      rw [update_of_ne (hne z h2)]; exact h1 h2

section WithFrame

variable {σ : X.S} {hσ : σ ∈ 𝔤.T} {q : X.S → W →L[ℂ] W} {hu : ∀ᶠ z in 𝓝 σ, z ∉ 𝔤.T → IsUnit (q z)}
  {hh : ∀ᶠ z in 𝓝 σ, z ∉ 𝔤.T → HolAtW (fun x => Ring.inverse (𝔤.g z x) * q x) z}

@[simp] lemma withFrame_T : (𝔤.withFrame hσ q hu hh).T = 𝔤.T := rfl

lemma withFrame_g_self : (𝔤.withFrame hσ q hu hh).g σ = q := by
  classical exact update_self (f := 𝔤.g) σ q

lemma withFrame_g_of_ne {y : X.S} (hy : y ≠ σ) : (𝔤.withFrame hσ q hu hh).g y = 𝔤.g y := by
  classical exact update_of_ne (f := 𝔤.g) hy q

lemma withFrame_dfun (η : X.S → W) : (𝔤.withFrame hσ q hu hh).dfun η = 𝔤.dfun η := by
  funext z
  by_cases hz : z ∈ 𝔤.T
  · rw [dfun_of_mem hz]; exact dfun_of_mem hz
  · have hne : z ≠ σ := fun h => hz (h ▸ hσ)
    rw [dfun, dfun, if_neg hz, if_neg (by exact hz), withFrame_g_of_ne hne]

end WithFrame

/-- Two systems with the same exceptional set, whose frames differ by holomorphic invertible matrices,
have the same index. -/
theorem index_eq_of_frames {𝔤 𝔤' : FrameSystem X W} (h : 𝔤.IsFinite) (hT : 𝔤.T = 𝔤'.T)
    (hf : ∀ y, ∃ h : X.S → W →L[ℂ] W, HolAtW h y ∧ IsUnit (h y) ∧
      ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → 𝔤'.g y z = 𝔤.g y z * h z) : 𝔤'.IsFinite ∧ 𝔤'.index = 𝔤.index :=
  Iso.index ⟨fun _ => 1, hT, fun _ _ => isUnit_one, fun y => by
    obtain ⟨h, h1, h2, h3⟩ := hf y
    exact ⟨h, h1, h2, h3.mono fun z hz hzT => by rw [hz hzT, one_mul]⟩⟩ h

/-- The converse of the finiteness in `index_eq_of_frames`. -/
theorem finite_of_frames {𝔤 𝔤' : FrameSystem X W} (h : 𝔤'.IsFinite) (hT : 𝔤.T = 𝔤'.T)
    (hf : ∀ y, ∃ h : X.S → W →L[ℂ] W, HolAtW h y ∧ IsUnit (h y) ∧
      ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → 𝔤'.g y z = 𝔤.g y z * h z) : 𝔤.IsFinite :=
  (Iso.index (Iso.symm ⟨fun _ => 1, hT, fun _ _ => isUnit_one, fun y => by
    obtain ⟨h, h1, h2, h3⟩ := hf y
    exact ⟨h, h1, h2, h3.mono fun z hz hzT => by rw [hz hzT, one_mul]⟩⟩) h).1

lemma exists_frame_refl (y : X.S) (G : X.S → W →L[ℂ] W) (T : Finset X.S) :
    ∃ h : X.S → W →L[ℂ] W, HolAtW h y ∧ IsUnit (h y) ∧ ∀ᶠ z in 𝓝 y, z ∉ T → G z = G z * h z :=
  ⟨fun _ => 1, HolAtW.const _, isUnit_one, Eventually.of_forall fun z _ => (mul_one _).symm⟩

end FrameSystem

/-! ## 3. The elementary matrix -/

/-- The matrix `κ p + (1 - p)`. -/
def stepMat (κ : X.S → ℂ) (p : W →L[ℂ] W) (z : X.S) : W →L[ℂ] W := κ z • p + (1 - p)

section StepMat

variable {κ : X.S → ℂ} {p : W →L[ℂ] W} {z y : X.S}

lemma holAtW_stepMat (hκ : HolAtW κ y) : HolAtW (stepMat κ p) y :=
  (hκ.smul (HolAtW.const p)).add (HolAtW.const _)

lemma stepMat_mul (hp : p * p = p) (κ' : X.S → ℂ) :
    stepMat κ p z * stepMat κ' p z = stepMat (fun x => κ x * κ' x) p z := by
  have h1 : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have h2 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  have h3 : (1 - p) * (1 - p) = 1 - p := by rw [mul_sub, mul_one, h1, sub_zero]
  simp only [stepMat, mul_add, add_mul, hp, smul_mul_assoc, mul_smul_comm, h1, h2,
    h3, smul_zero, add_zero, zero_add]
  rw [smul_smul, mul_comm]

lemma stepMat_eq_one (h : κ z = 1) : stepMat κ p z = 1 := by
  rw [stepMat, h, one_smul, add_sub_cancel]

lemma stepMat_mul_inv (hp : p * p = p) (h : κ z ≠ 0) :
    stepMat κ p z * stepMat (fun x => (κ x)⁻¹) p z = 1 := by
  rw [stepMat_mul hp, stepMat_eq_one (mul_inv_cancel₀ h)]

lemma stepMat_inv_mul (hp : p * p = p) (h : κ z ≠ 0) :
    stepMat (fun x => (κ x)⁻¹) p z * stepMat κ p z = 1 := by
  rw [stepMat_mul hp, stepMat_eq_one (inv_mul_cancel₀ h)]

lemma isUnit_stepMat (hp : p * p = p) (h : κ z ≠ 0) : IsUnit (stepMat κ p z) :=
  ⟨⟨_, _, stepMat_mul_inv hp h, stepMat_inv_mul hp h⟩, rfl⟩

lemma inverse_stepMat (hp : p * p = p) (h : κ z ≠ 0) :
    Ring.inverse (stepMat κ p z) = stepMat (fun x => (κ x)⁻¹) p z :=
  Ring.inverse_unit (⟨_, _, stepMat_mul_inv hp h, stepMat_inv_mul hp h⟩ : (W →L[ℂ] W)ˣ)

end StepMat

/-- **Division by the coordinate**: `h` holomorphic near `y` with `p (h y) = 0` is
`(w p + (1 - p)) h'` with `h'` holomorphic. -/
lemma exists_div_stepMat {p : W →L[ℂ] W} (hp : p * p = p) {h : X.S → W} {y : X.S} (hh : HolAtW h y)
    (h0 : p (h y) = 0) : ∃ h' : X.S → W, HolAtW h' y ∧
      ∀ᶠ z in 𝓝 y, h z = stepMat (ctr y) p z (h' z) := by
  have h1 : AnalyticAt ℂ (fun w => p (h ((ctr y).symm w))) 0 := (HolAtW.const p).clm_apply hh
  have h2 : (fun w => p (h ((ctr y).symm w))) 0 = 0 := by beta_reduce; rw [ctr_symm_zero, h0]
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℂ → W, AnalyticAt ℂ k 0 ∧
      ∀ᶠ w in 𝓝 0, p (h ((ctr y).symm w)) = w • k w := by
    have h3 := (natCast_le_analyticOrderAt h1 (n := 1)).1 (by
      rw [Nat.cast_one, Order.one_le_iff_ne_zero]
      exact fun h => (h1.analyticOrderAt_eq_zero.1 h) h2)
    obtain ⟨k, hk, hk'⟩ := h3
    exact ⟨k, hk, hk'.mono fun w hw => by rw [hw, sub_zero, pow_one]⟩
  have hkS : HolAtW (fun z => k (ctr y z)) y := by
    refine AnalyticAt.congr hk ?_
    filter_upwards [(ctr y).open_target.mem_nhds (zero_mem_ctr y)] with w hw
    rw [(ctr y).right_inv hw]
  refine ⟨fun z => p (k (ctr y z)) + (1 - p) (h z), ((HolAtW.const p).clm_apply hkS).add
    ((HolAtW.const (1 - p)).clm_apply hh), ?_⟩
  have h4 : ∀ᶠ z in 𝓝 y, p (h ((ctr y).symm (ctr y z))) = ctr y z • k (ctr y z) := by
    refine (eventually_chart (P := fun w => p (h ((ctr y).symm w)) = w • k w) (mem_ctr y)).2 ?_
    rwa [ctr_self]
  have hpp : ∀ v, p (p v) = p v := fun v => congrArg (fun L : W →L[ℂ] W => L v) hp
  filter_upwards [h4, eventually_mem_ctr y] with z h5 h6
  rw [(ctr y).left_inv h6] at h5
  have h7 : p (h z) = ctr y z • p (k (ctr y z)) := by
    have := congrArg p h5
    rwa [hpp, map_smul] at this
  change h z = ctr y z • p (p (k (ctr y z)) + (h z - p (h z))) +
    ((p (k (ctr y z)) + (h z - p (h z))) - p (p (k (ctr y z)) + (h z - p (h z))))
  rw [map_add, map_sub, hpp, hpp, sub_self, add_zero, ← h7]; abel

/-! ## 4. The index of the modified system -/

namespace FrameSystem

variable {𝔤 : FrameSystem X W} {σ : X.S}

lemma ctr_ne_zero_off (hσ : σ ∈ 𝔤.T) : ∀ᶠ z in 𝓝 σ, z ∉ 𝔤.T → ctr σ z ≠ 0 := by
  filter_upwards [eventually_mem_ctr σ] with z h1 h2 using ctr_ne_zero h1 fun h => h2 (h ▸ hσ)

variable (𝔤) in
/-- **The elementary modification** at `σ ∈ T`: the frame `g` is replaced by `g (w p + (1 - p))`. -/
def step (hσ : σ ∈ 𝔤.T) {p : W →L[ℂ] W} (hp : p * p = p) : FrameSystem X W :=
  𝔤.withFrame hσ (fun z => 𝔤.g σ z * stepMat (ctr σ) p z)
    (by filter_upwards [𝔤.unit σ, ctr_ne_zero_off hσ] with z h1 h2 h3
        exact (h1 h3).mul (isUnit_stepMat hp (h2 h3)))
    (by filter_upwards [𝔤.hol σ, (holAtW_chart (ctr_hol σ) (mem_ctr σ)).eventually] with z h1 h2 h3
        exact ((h1 h3).mul (holAtW_stepMat (p := p) h2)).congr
          (Eventually.of_forall fun x => mul_assoc _ _ _))

lemma step_T (hσ : σ ∈ 𝔤.T) {p : W →L[ℂ] W} (hp : p * p = p) : (𝔤.step hσ hp).T = 𝔤.T := rfl

lemma step_g_self (hσ : σ ∈ 𝔤.T) {p : W →L[ℂ] W} (hp : p * p = p) (z : X.S) :
    (𝔤.step hσ hp).g σ z = 𝔤.g σ z * stepMat (ctr σ) p z :=
  congrFun withFrame_g_self z

lemma step_g_of_ne (hσ : σ ∈ 𝔤.T) {p : W →L[ℂ] W} (hp : p * p = p) {y : X.S} (hy : y ≠ σ) :
    (𝔤.step hσ hp).g y = 𝔤.g y := withFrame_g_of_ne hy

/-- The smooth function `f` with `η = (g y) f` near `y`. -/
def germ (η : 𝔤.sec) (y : X.S) : X.S → W := (η.2.2 y).choose

lemma germ_smooth (η : 𝔤.sec) (y : X.S) : SmoothNear (𝔤.germ η y) y := (η.2.2 y).choose_spec.1

lemma germ_eq (η : 𝔤.sec) (y : X.S) : ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → η.1 z = 𝔤.g y z (𝔤.germ η y z) :=
  (η.2.2 y).choose_spec.2

lemma germ_unique {f f' : X.S → W} {y : X.S} (hf : SmoothNear f y) (hf' : SmoothNear f' y)
    (h : ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → 𝔤.g y z (f z) = 𝔤.g y z (f' z)) : f =ᶠ[𝓝 y] f' := by
  refine eventuallyEq_of_off (T := 𝔤.T) hf hf' ?_
  filter_upwards [h, 𝔤.unit y] with z h1 h2 h3
  have := congrArg (fun v => Ring.inverse (𝔤.g y z) v) (h1 h3)
  beta_reduce at this
  rwa [ringInverse_mul_apply (h2 h3), ringInverse_mul_apply (h2 h3)] at this

lemma germ_unique' {η : 𝔤.sec} {f : X.S → W} {y : X.S} (hf : SmoothNear f y)
    (h : ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → η.1 z = 𝔤.g y z (f z)) : 𝔤.germ η y =ᶠ[𝓝 y] f := by
  refine germ_unique (𝔤 := 𝔤) (𝔤.germ_smooth η y) hf ?_
  filter_upwards [h, 𝔤.germ_eq η y] with z h1 h2 h3
  rw [← h2 h3, h1 h3]

variable (𝔤) in
/-- **The value of a section at `y`** in the frame `g y`. -/
def valAt (y : X.S) : 𝔤.sec →ₗ[ℂ] W where
  toFun η := 𝔤.germ η y y
  map_add' η η' := by
    refine (germ_unique' (f := fun z => 𝔤.germ η y z + 𝔤.germ η' y z)
      ((𝔤.germ_smooth η y).add (𝔤.germ_smooth η' y)) ?_).self_of_nhds
    filter_upwards [𝔤.germ_eq η y, 𝔤.germ_eq η' y] with z h1 h2 h3
    rw [map_add, ← h1 h3, ← h2 h3]; rfl
  map_smul' c η := by
    refine (germ_unique' (f := fun z => c • 𝔤.germ η y z)
      ((SmoothNear.const c).smulC (𝔤.germ_smooth η y)) ?_).self_of_nhds
    filter_upwards [𝔤.germ_eq η y] with z h1 h3
    rw [map_smul, ← h1 h3]; rfl

lemma valAt_eq {η : 𝔤.sec} {f : X.S → W} {y : X.S} (hf : SmoothNear f y)
    (h : ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → η.1 z = 𝔤.g y z (f z)) : 𝔤.valAt y η = f y :=
  (germ_unique' hf h).self_of_nhds

section Step

variable (hσ : σ ∈ 𝔤.T) {p : W →L[ℂ] W} (hp : p * p = p)

lemma step_mem_sec {η : X.S → W} (h : η ∈ (𝔤.step hσ hp).sec) : η ∈ 𝔤.sec := by
  refine ⟨h.1, fun y => ?_⟩
  obtain ⟨f, hf, h1⟩ := h.2 y
  by_cases hy : y = σ
  · subst hy
    refine ⟨fun z => stepMat (ctr y) p z (f z),
      (holAtW_stepMat (holAtW_chart (ctr_hol y) (mem_ctr y))).smoothNear.clm_applyC hf, ?_⟩
    filter_upwards [h1] with z h2 h3
    rw [h2 h3, step_g_self]; rfl
  · refine ⟨f, hf, ?_⟩
    filter_upwards [h1] with z h2 h3
    rw [h2 h3, step_g_of_ne hσ hp hy]

lemma step_mem_frm {η : X.S → W} (h : η ∈ (𝔤.step hσ hp).frm) : η ∈ 𝔤.frm := by
  refine ⟨h.1, fun y => ?_⟩
  obtain ⟨f, hf, h1⟩ := h.2 y
  by_cases hy : y = σ
  · subst hy
    refine ⟨fun z => stepMat (ctr y) p z (f z),
      (holAtW_stepMat (holAtW_chart (ctr_hol y) (mem_ctr y))).smoothNear.clm_applyC hf, ?_⟩
    filter_upwards [h1] with z h2 h3
    rw [h2 h3, step_g_self]; rfl
  · refine ⟨f, hf, ?_⟩
    filter_upwards [h1] with z h2 h3
    rw [h2 h3, step_g_of_ne hσ hp hy]

/-- The converse, for a section whose germ at `σ` is `g e f`. -/
lemma mem_step_sec {η : X.S → W} (h : η ∈ 𝔤.sec)
    (h' : ∃ f : X.S → W, SmoothNear f σ ∧
      ∀ᶠ z in 𝓝 σ, z ∉ 𝔤.T → η z = 𝔤.g σ z (stepMat (ctr σ) p z (f z))) :
    η ∈ (𝔤.step hσ hp).sec := by
  refine ⟨h.1, fun y => ?_⟩
  by_cases hy : y = σ
  · subst hy
    obtain ⟨f, hf, h1⟩ := h'
    refine ⟨f, hf, ?_⟩
    filter_upwards [h1] with z h2 h3
    rw [h2 h3, step_g_self]; rfl
  · obtain ⟨f, hf, h1⟩ := h.2 y
    refine ⟨f, hf, ?_⟩
    filter_upwards [h1] with z h2 h3
    rw [h2 h3, step_g_of_ne hσ hp hy]

lemma mem_step_frm {η : X.S → W} (h : η ∈ 𝔤.frm)
    (h' : ∃ f : X.S → W, SmoothNear f σ ∧
      ∀ᶠ z in 𝓝 σ, z ∉ 𝔤.T → η z = cf σ z • 𝔤.g σ z (stepMat (ctr σ) p z (f z))) :
    η ∈ (𝔤.step hσ hp).frm := by
  refine ⟨h.1, fun y => ?_⟩
  by_cases hy : y = σ
  · subst hy
    obtain ⟨f, hf, h1⟩ := h'
    refine ⟨f, hf, ?_⟩
    filter_upwards [h1] with z h2 h3
    rw [h2 h3, step_g_self]; rfl
  · obtain ⟨f, hf, h1⟩ := h.2 y
    refine ⟨f, hf, ?_⟩
    filter_upwards [h1] with z h2 h3
    rw [h2 h3, step_g_of_ne hσ hp hy]

/-- The inclusion of the sections of the modified system. -/
def stepSec : (𝔤.step hσ hp).sec →ₗ[ℂ] 𝔤.sec :=
  Submodule.inclusion fun _ h => step_mem_sec hσ hp h

/-- The inclusion of the forms of the modified system. -/
def stepFrm : (𝔤.step hσ hp).frm →ₗ[ℂ] 𝔤.frm :=
  Submodule.inclusion fun _ h => step_mem_frm hσ hp h

lemma surfaceDbar_stepMat {k : X.S → W} (hk : SmoothNear k σ) :
    ∀ᶠ z in 𝓝 σ, surfaceDbar (ctr σ) (fun x => stepMat (ctr σ) p x (k x)) z =
      stepMat (ctr σ) p z (surfaceDbar (ctr σ) k z) := by
  filter_upwards [(holAtW_stepMat (p := p) (holAtW_chart (ctr_hol σ) (mem_ctr σ))).eventually,
    hk.eventually_near, eventually_mem_ctr σ] with z h1 h2 h3
  have h4 := dbarW_clm_apply (h := fun w => stepMat (ctr σ) p ((ctr σ).symm w))
    (f := fun w => k ((ctr σ).symm w)) (z := ctr σ z)
    (h1.read (ctr_hol σ) h3).differentiableAt (h2.differentiableAt (ctr_hol σ) h3)
  rw [(ctr σ).left_inv h3] at h4
  exact h4

lemma surfaceDbar_sub_near {f k : X.S → W} (hf : SmoothNear f σ) (hk : SmoothNear k σ) :
    ∀ᶠ z in 𝓝 σ, surfaceDbar (ctr σ) (fun x => f x - k x) z =
      surfaceDbar (ctr σ) f z - surfaceDbar (ctr σ) k z := by
  filter_upwards [hf.eventually_near, hk.eventually_near, eventually_mem_ctr σ] with z h1 h2 h3
  exact dbarW_sub (h1.differentiableAt (ctr_hol σ) h3) (h2.differentiableAt (ctr_hol σ) h3)

/-- Forms `(g σ) s = (g σ) s'` have `s = s'`. -/
lemma frm_germ_unique {f f' : X.S → W} (hf : SmoothNear f σ) (hf' : SmoothNear f' σ)
    (h : ∀ᶠ z in 𝓝 σ, z ∉ 𝔤.T → cf σ z • 𝔤.g σ z (f z) = cf σ z • 𝔤.g σ z (f' z)) :
    f =ᶠ[𝓝 σ] f' := by
  refine germ_unique (𝔤 := 𝔤) hf hf' ?_
  filter_upwards [h, eventually_mem_ctr σ] with z h1 h2 h3
  exact smul_right_injective W (cf_ne_zero h2) (h1 h3)

variable [FiniteDimensional ℂ W]

/-- **An elementary modification lowers the index by the rank of the idempotent.** -/
theorem index_step : (𝔤.IsFinite ↔ (𝔤.step hσ hp).IsFinite) ∧
    ((𝔤.step hσ hp).IsFinite →
      𝔤.index = (𝔤.step hσ hp).index + finrank ℂ (LinearMap.range (p : W →ₗ[ℂ] W))) := by
  have hpp : ∀ v, p (p v) = p v := fun v => congrArg (fun L : W →L[ℂ] W => L v) hp
  have hκ : HolAtW (ctr σ) σ := holAtW_chart (ctr_hol σ) (mem_ctr σ)
  have he : HolAtW (stepMat (ctr σ) p) σ := holAtW_stepMat hκ
  have hp0 : ∀ v, p (stepMat (ctr σ) p σ v) = 0 := fun v => by
    simp [stepMat, hpp]
  let J := stepFrm hσ hp
  let φ : (LinearMap.range J).comap 𝔤.D →ₗ[ℂ] LinearMap.range (p : W →ₗ[ℂ] W) :=
    ((p : W →ₗ[ℂ] W).rangeRestrict ∘ₗ 𝔤.valAt σ) ∘ₗ Submodule.subtype _
  have hφv : ∀ a, (φ a).1 = p (𝔤.valAt σ a.1) := fun a => rfl
  have hJ : Injective J := Submodule.inclusion_injective _
  have hI : Injective (stepSec hσ hp) := Submodule.inclusion_injective _
  have hcomm : ∀ a, 𝔤.D (stepSec hσ hp a) = J ((𝔤.step hσ hp).D a) := fun a =>
    Subtype.ext (withFrame_dfun (𝔤 := 𝔤) a.1).symm
  have hsurj : ∀ b, ∃ a b', b = 𝔤.D a + J b' := by
    intro b
    obtain ⟨s, hs, h1⟩ := b.2.2 σ
    obtain ⟨k, hk, h2⟩ := exists_dbarS_near (ctr_hol σ) (mem_ctr σ) hs
    obtain ⟨η, hη, h3, -⟩ := 𝔤.exists_sec_near hk univ_mem
    have h4 := dfun_eq hk h3
    refine ⟨⟨η, hη⟩, ⟨b.1 - 𝔤.dfun η, mem_step_frm hσ hp
      (𝔤.frm.sub_mem b.2 (dfun_mem hη)) ⟨fun _ => 0, SmoothNear.const 0, ?_⟩⟩, ?_⟩
    · filter_upwards [h1, h2, h4] with z h5 h6 h7 hz
      rw [Pi.sub_apply, h5 hz, h7 hz, h6, sub_self, map_zero, map_zero, smul_zero]
    · exact Subtype.ext (add_sub_cancel _ _).symm
  have hφ : Surjective φ := by
    rintro ⟨_, v, rfl⟩
    obtain ⟨η, hη, h3, -⟩ := 𝔤.exists_sec_near (y := σ) (f := fun _ => v) (SmoothNear.const v)
      univ_mem
    have h4 := dfun_eq (SmoothNear.const v) h3
    refine ⟨⟨⟨η, hη⟩, ⟨𝔤.dfun η, mem_step_frm hσ hp (dfun_mem hη)
      ⟨fun _ => 0, SmoothNear.const 0, ?_⟩⟩, rfl⟩, Subtype.ext ?_⟩
    · filter_upwards [h4] with z h5 hz
      rw [h5 hz, surfaceDbar, dbarW_eq, fderiv_fun_const]
      simp
    · rw [hφv]
      exact congrArg p (valAt_eq (SmoothNear.const v) h3)
  have hker : ∀ a, φ a = 0 ↔ ∃ a', stepSec hσ hp a' = a := by
    intro a
    have hv : φ a = 0 ↔ p (𝔤.valAt σ a.1) = 0 := by
      rw [← hφv]; exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
    rw [hv]
    constructor
    · intro h0
      obtain ⟨b, hb⟩ := a.2
      have hb' : b.1 = 𝔤.dfun a.1.1 := congrArg Subtype.val hb
      obtain ⟨s, hs, h1⟩ := b.2.2 σ
      set f := 𝔤.germ a.1 σ
      have hf : SmoothNear f σ := 𝔤.germ_smooth a.1 σ
      have h2 := dfun_eq hf (𝔤.germ_eq a.1 σ)
      have h3 : surfaceDbar (ctr σ) f =ᶠ[𝓝 σ] fun z => stepMat (ctr σ) p z (s z) := by
        refine frm_germ_unique (𝔤 := 𝔤) (smoothNear_surfaceDbar (ctr_hol σ) (mem_ctr σ) hf)
          (he.smoothNear.clm_applyC hs) ?_
        filter_upwards [h1, h2] with z h4 h5 hz
        rw [← h5 hz, ← hb', h4 hz, step_g_self]; rfl
      obtain ⟨k, hk, h4⟩ := exists_dbarS_near (ctr_hol σ) (mem_ctr σ) hs
      have hek : SmoothNear (fun z => stepMat (ctr σ) p z (k z)) σ := he.smoothNear.clm_applyC hk
      have hh : HolAtW (fun z => f z - stepMat (ctr σ) p z (k z)) σ := by
        refine holAtW_of_dbar_zero' (ctr_hol σ) (mem_ctr σ) (hf.sub hek)
          (mem_nhdsWithin_of_mem_nhds ?_)
        filter_upwards [surfaceDbar_sub_near hf hek, surfaceDbar_stepMat (p := p) hk, h3, h4]
          with z h5 h6 h7 h8
        rw [h5, h6, h7, h8, sub_self]
      obtain ⟨h', hh', h5⟩ := exists_div_stepMat hp hh (by
        rw [map_sub, hp0, sub_zero]; exact h0)
      refine ⟨⟨a.1.1, mem_step_sec hσ hp a.1.2 ⟨fun z => k z + h' z, hk.add hh'.smoothNear, ?_⟩⟩,
        rfl⟩
      filter_upwards [𝔤.germ_eq a.1 σ, h5] with z h6 h7 hz
      rw [h6 hz, map_add, ← h7, add_sub_cancel]
    · rintro ⟨a', ha'⟩
      obtain ⟨f, hf, h1⟩ := a'.2.2 σ
      have h2 : 𝔤.valAt σ a.1 = stepMat (ctr σ) p σ (f σ) := by
        refine valAt_eq (he.smoothNear.clm_applyC hf) ?_
        filter_upwards [h1] with z h3 hz
        rw [← ha']
        exact (h3 hz).trans (by rw [step_g_self]; rfl)
      rw [h2, hp0]
  exact ⟨hasFiniteIndex_extend_iff hJ hsurj hI hcomm φ hφ hker,
    linIndex_extend hJ hsurj hI hcomm φ hφ hker⟩

end Step

end FrameSystem

end GWMemoir.General
