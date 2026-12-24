import SFT.Orbit.StandardMaps
import SFT.Orbit.HalfCylinderMaps

/-!
# The space `Z_D` of maps on a nodal disk pair which are asymptotic to a periodic orbit

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Definitions 3.5, 3.6, D.3, D.5 and Lemma 3.7.

* `RN N = ℝᴺ`, `Tgt N = ℝ × ℝᴺ`; `crd i`, `i ∈ Option (Fin N)`: the coordinates of `ℝ × ℝᴺ` (`none` is the first
  factor); `ofCrd`.
* `halfMapsV`: the maps `J × S¹ → ℝ × ℝᴺ` of class `H^{k,d}`, `J = [0,∞)` or `(-∞,0]`.
* `diskMaps N hd hk D`: the space `H^{k,d}(D, ℝ × ℝᴺ)` of the pairs `(h^x, h^y)` of maps on the punctured disks
  such that `h^x ∘ σ⁺_x̂` and `h^y ∘ σ⁻_ŷ` are of class `H^{k,d}`; `mem_diskMaps_iff`: it is enough to have this
  for one decoration.
* `IsOrbitClass` (Definitions 3.5, D.3): `v` is of class `H^{k,d}_γ` if `v(s,t) - (Ts + c, γ(kt))` is of class
  `H^{k,d}`, for some `c` and `γ ∈ [γ]`.
* **`IsZD`**, **`ZD D o`** (Definitions 3.6, D.5): the triples `(ũ^x, [x̂, ŷ], ũ^y)` such that `ũ^x ∘ σ⁺_x̂` and
  `ũ^y ∘ σ⁻_ŷ` are of this class, with the same directional limits at `t = 0`:
  `lim_{s→∞} u^x ∘ σ⁺_x̂(s,0) = lim_{s'→-∞} u^y ∘ σ⁻_ŷ(s',0)`.  In Definition D.5 the condition is written as "limit
  `= 0`"; we read it as the equality of the two limits, as in Definition 3.6.  There is no condition on
  the constants.  `IsZD.of_angle`: the condition holds for all representatives of the angle.
* **`lemma_3_7`**: `(q, h) ↦ (q^x + h^x, [x̂, ŷ], q^y + h^y)` is a bijection `S_γ × H^{k,d}(D, ℝ × ℝᴺ) → Z_D`, for
  every `d > 0` and `k ≥ 2`, in particular for `(3, δ₀)`; `psi`, **`psiEquiv`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

/-! ## 1. The target `ℝ × ℝᴺ` -/

/-- `ℝᴺ`. -/
abbrev RN (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- `ℝ × ℝᴺ`. -/
abbrev Tgt (N : ℕ) := ℝ × RN N

variable {N : ℕ}

/-- The coordinates of `ℝ × ℝᴺ`. -/
def crd : Option (Fin N) → Tgt N → ℝ
  | none, p => p.1
  | some i, p => p.2 i

/-- The point with given coordinates. -/
def ofCrd (a : Option (Fin N) → ℝ) : Tgt N := (a none, WithLp.toLp 2 fun i => a (some i))

@[simp] lemma crd_ofCrd (a : Option (Fin N) → ℝ) (i : Option (Fin N)) : crd i (ofCrd a) = a i := by
  cases i <;> rfl

lemma crd_ext {p q : Tgt N} (h : ∀ i, crd i p = crd i q) : p = q :=
  Prod.ext (h none) (PiLp.ext fun i => h (some i))

@[simp] lemma ofCrd_crd (p : Tgt N) : ofCrd (fun i => crd i p) = p :=
  crd_ext fun i => crd_ofCrd _ i

@[simp] lemma crd_add (i : Option (Fin N)) (p q : Tgt N) : crd i (p + q) = crd i p + crd i q := by
  cases i <;> rfl

@[simp] lemma crd_sub (i : Option (Fin N)) (p q : Tgt N) : crd i (p - q) = crd i p - crd i q := by
  cases i <;> rfl

@[simp] lemma crd_smul (i : Option (Fin N)) (c : ℝ) (p : Tgt N) : crd i (c • p) = c * crd i p := by
  cases i <;> rfl

@[simp] lemma crd_zero (i : Option (Fin N)) : crd i (0 : Tgt N) = 0 := by
  cases i <;> rfl

lemma continuous_ofCrd : Continuous (ofCrd (N := N)) :=
  (continuous_apply none).prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_apply (some i)))

/-! ## 2. Maps of class `H^{k,d}` on half-cylinders and on disk pairs -/

section Maps

variable {I J : Set ℝ} {d : ℝ} (hd : 0 ≤ d) {k : ℕ} (hk : 2 ≤ k)

variable (J N) in
/-- The maps `J × S¹ → ℝ × ℝᴺ` of class `H^{k,d}`. -/
def halfMapsV : Submodule ℝ (J × S1 → Tgt N) where
  carrier := {v | ∀ i, (fun p => crd i (v p)) ∈ halfMaps J hd hk}
  add_mem' {v w} hv hw i := by
    have e : (fun p => crd i ((v + w) p)) = (fun p => crd i (v p)) + fun p => crd i (w p) :=
      funext fun p => crd_add i _ _
    rw [e]; exact add_mem (hv i) (hw i)
  zero_mem' i := by
    have e : (fun p => crd i ((0 : J × S1 → Tgt N) p)) = 0 := funext fun p => crd_zero i
    rw [e]; exact zero_mem _
  smul_mem' c v hv i := by
    have e : (fun p => crd i ((c • v) p)) = c • fun p => crd i (v p) :=
      funext fun p => crd_smul i c _
    rw [e]; exact (halfMaps J hd hk).smul_mem c (hv i)

variable {hd hk}

lemma mem_halfMapsV {v : J × S1 → Tgt N} :
    v ∈ halfMapsV N J hd hk ↔ ∀ i, (fun p => crd i (v p)) ∈ halfMaps J hd hk := Iff.rfl

lemma rotateV_mem {v : J × S1 → Tgt N} (hv : v ∈ halfMapsV N J hd hk) (θ : S1) :
    (fun p : J × S1 => v (p.1, p.2 + θ)) ∈ halfMapsV N J hd hk := fun i => rotate_mem (hv i) θ

/-- For `d > 0` the maps of class `H^{k,d}` tend to `0` as `|s| → ∞`. -/
lemma tendsto_zero_of_mem {v : J × S1 → Tgt N} (hd0 : 0 < d) (hv : v ∈ halfMapsV N J hd hk) (t : S1)
    {F : Filter J} (hF : Tendsto (fun s : J => |(s : ℝ)|) F atTop) :
    Tendsto (fun s : J => v (s, t)) F (𝓝 0) := by
  have h : Tendsto (fun s : J => fun i => crd i (v (s, t))) F (𝓝 fun _ => 0) := by
    refine tendsto_pi_nhds.2 fun i => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨S, hS⟩ := exists_lt_of_mem hd0 (hv i) hε
    filter_upwards [hF.eventually_ge_atTop S] with s hs
    rw [Real.dist_eq, sub_zero]
    exact hS (s, t) hs
  have h2 := (continuous_ofCrd (N := N)).continuousAt.tendsto.comp h
  have e : ofCrd (fun _ => (0 : ℝ)) = (0 : Tgt N) := crd_ext fun i => by simp
  rw [e] at h2
  refine h2.congr fun s => ?_
  exact ofCrd_crd _

/-- For `d > 0` a map of class `H^{k,d}` which does not depend on `s` is `0`. -/
lemma eq_zero_of_indepV (hI : HalfSet I J) (hd0 : 0 < d) {v : J × S1 → Tgt N}
    (hv : v ∈ halfMapsV N J hd hk) (h : ∀ (s s' : J) (t : S1), v (s, t) = v (s', t)) : v = 0 := by
  funext p
  refine crd_ext fun i => ?_
  have := eq_zero_of_indep hI hd0 (hv i) fun s s' t => by rw [h s s' t]
  simpa using congrFun this p

variable (D : DiskPair) (N) (hd hk) in
/-- **The space `H^{k,d}(D, ℝ × ℝᴺ)`** of pairs of maps on the punctured disks. -/
def diskMaps : Submodule ℝ ((D.X.Punct → Tgt N) × (D.Y.Punct → Tgt N)) where
  carrier := {h | (∀ x, (fun p => h.1 (sigmaP x p)) ∈ halfMapsV N (Ici 0) hd hk) ∧
    ∀ y, (fun p => h.2 (sigmaN y p)) ∈ halfMapsV N (Iic 0) hd hk}
  add_mem' h h' := ⟨fun x => add_mem (h.1 x) (h'.1 x), fun y => add_mem (h.2 y) (h'.2 y)⟩
  zero_mem' := ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
  smul_mem' c _ h := ⟨fun x => Submodule.smul_mem _ c (h.1 x),
    fun y => Submodule.smul_mem _ c (h.2 y)⟩

variable {D : DiskPair}

/-- **It is enough to test the class for one pair of decorations.** -/
theorem mem_diskMaps_iff (x : D.X.Dec) (y : D.Y.Dec)
    {h : (D.X.Punct → Tgt N) × (D.Y.Punct → Tgt N)} : h ∈ diskMaps N hd hk D ↔
      (fun p => h.1 (sigmaP x p)) ∈ halfMapsV N (Ici 0) hd hk ∧
        (fun p => h.2 (sigmaN y p)) ∈ halfMapsV N (Iic 0) hd hk := by
  refine ⟨fun H => ⟨H.1 x, H.2 y⟩, fun H => ⟨fun x' => ?_, fun y' => ?_⟩⟩
  · have h1 := rotateV_mem H.1 (-(x' -ᵥ x))
    have e : (fun p => h.1 (sigmaP x' p)) =
        fun p : HalfP => h.1 (sigmaP x (p.1, p.2 + -(x' -ᵥ x))) := funext fun p => by
      conv_lhs => rw [← vsub_vadd x' x, sigmaP_vadd]
      rfl
    rw [e]; exact h1
  · have h1 := rotateV_mem H.2 (y' -ᵥ y)
    have e : (fun p => h.2 (sigmaN y' p)) =
        fun p : HalfN => h.2 (sigmaN y (p.1, p.2 + (y' -ᵥ y))) := funext fun p => by
      conv_lhs => rw [← vsub_vadd y' y, sigmaN_vadd]
      rfl
    rw [e]; exact h1

/-- `H^{k',d'}(D) ⊆ H^{k,d}(D)` for `k ≤ k'`, `d ≤ d'`. -/
theorem diskMaps_mono {d' : ℝ} (hd' : 0 ≤ d') {k' : ℕ} (hk' : 2 ≤ k') (hkk : k ≤ k')
    (hdd : d ≤ d') : diskMaps N hd' hk' D ≤ diskMaps N hd hk D := fun _ h =>
  ⟨fun x i => halfMaps_mono halfPos hd' hk' hkk hdd (h.1 x i),
    fun y i => halfMaps_mono halfNeg hd' hk' hkk hdd (h.2 y i)⟩

end Maps

/-! ## 3. The space `Z_D` -/

section ZD

variable {D : DiskPair} (o : OrbitRN N) {d : ℝ} (hd : 0 ≤ d) {k : ℕ} (hk : 2 ≤ k)

/-- **The class `H^{k,d}_γ`** (Definitions 3.5 and D.3): `v : J × S¹ → ℝ × ℝᴺ` such that
`v(s,t) - (Ts + c, γ(kt))` is of class `H^{k,d}`. -/
def IsOrbitClass {J : Set ℝ} (v : J × S1 → Tgt N) (γ : S1 → RN N) (c : ℝ) : Prop :=
  (fun p => v p - orbitCyl o.T o.k γ c p.1 p.2) ∈ halfMapsV N J hd hk

/-- The condition of Definition 3.6 for `(ũ^x, [x̂, ŷ], ũ^y)` and the representative `(x̂, ŷ)`. -/
structure IsZDFor (u : Triple D (RN N)) (x : D.X.Dec) (y : D.Y.Dec) : Prop where
  angle : u.2.1 = ang x y
  classX : ∃ γ ∈ o.cls, ∃ c, IsOrbitClass o hd hk (fun p : HalfP => u.1 (sigmaP x p)) γ c
  classY : ∃ γ ∈ o.cls, ∃ c, IsOrbitClass o hd hk (fun p : HalfN => u.2.2 (sigmaN y p)) γ c
  limits : ∃ p, Tendsto (fun s : Ici (0 : ℝ) => (u.1 (sigmaP x (s, 0))).2) atTop (𝓝 p) ∧
    Tendsto (fun s : Iic (0 : ℝ) => (u.2.2 (sigmaN y (s, 0))).2) atBot (𝓝 p)

/-- **Definition 3.6**: `(ũ^x, [x̂, ŷ], ũ^y)` belongs to `Z_D^{k,d}(ℝ × ℝᴺ, γ)`. -/
def IsZD (u : Triple D (RN N)) : Prop := ∃ x y, IsZDFor o hd hk u x y

variable {o hd hk}

lemma tendsto_abs_Ici : Tendsto (fun s : Ici (0 : ℝ) => |(s : ℝ)|) atTop atTop := by
  refine tendsto_atTop.2 fun S => ?_
  filter_upwards [eventually_ge_atTop (⟨max S 0, mem_Ici.2 (le_max_right _ _)⟩ : Ici (0 : ℝ))] with s hs
  exact (le_max_left S 0).trans ((show max S 0 ≤ (s : ℝ) from hs).trans (le_abs_self _))

lemma tendsto_abs_Iic : Tendsto (fun s : Iic (0 : ℝ) => |(s : ℝ)|) atBot atTop := by
  refine tendsto_atTop.2 fun S => ?_
  filter_upwards [eventually_le_atBot (⟨min (-S) 0, mem_Iic.2 (min_le_right _ _)⟩ : Iic (0 : ℝ))] with s hs
  have h : (s : ℝ) ≤ -S := (show (s : ℝ) ≤ min (-S) 0 from hs).trans (min_le_left _ _)
  exact (le_neg_of_le_neg h).trans (neg_le_abs _)

/-- The directional limit of a map of class `H^{k,d}_γ` is `γ(kt)`. -/
lemma IsOrbitClass.tendsto {J : Set ℝ} (hd0 : 0 < d) {v : J × S1 → Tgt N} {γ : S1 → RN N} {c : ℝ}
    (hv : IsOrbitClass o hd hk v γ c) (t : S1) {F : Filter J}
    (hF : Tendsto (fun s : J => |(s : ℝ)|) F atTop) :
    Tendsto (fun s : J => (v (s, t)).2) F (𝓝 (γ (o.k • t))) := by
  have h1 := (continuous_snd.tendsto _).comp (tendsto_zero_of_mem hd0 hv t hF)
  have h2 := h1.add_const (γ (o.k • t))
  simp only [Prod.snd_zero, zero_add] at h2
  refine h2.congr fun s => ?_
  simp [orbitCyl]

lemma atTop_Ici_neBot : (atTop : Filter (Ici (0 : ℝ))).NeBot := by
  have : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, self_mem_Ici⟩⟩
  exact atTop_neBot

lemma atBot_Iic_neBot : (atBot : Filter (Iic (0 : ℝ))).NeBot := by
  have : Nonempty (Iic (0 : ℝ)) := ⟨⟨0, self_mem_Iic⟩⟩
  exact atBot_neBot

/-- The triple `(q^x + h^x, [x̂, ŷ], q^y + h^y)`. -/
def psiT (q : Triple D (RN N)) (h : (D.X.Punct → Tgt N) × (D.Y.Punct → Tgt N)) :
    Triple D (RN N) := (q.1 + h.1, q.2.1, q.2.2 + h.2)

/-- A standard map satisfies the formulas of Definition 3.3 for every representative of its angle. -/
lemma exists_isStdFor (q : StdMaps D o) {x : D.X.Dec} {y : D.Y.Dec} (h : q.1.2.1 = ang x y) :
    ∃ γ ∈ o.cls, ∃ cx cy, IsStdFor o q.1 γ cx x cy y := by
  obtain ⟨q, γ, hγ, cx, x', cy, y', hq⟩ := q
  obtain ⟨τ, rfl, rfl⟩ := ang_eq_iff.1 (h.symm.trans hq.angle)
  rw [isStdFor_iff] at hq
  exact ⟨_, o.shift_mem hγ _, cx, cy, isStdFor_iff.2 (hq.trans (stdTriple_vadd γ τ cx x cy y))⟩

/-- `Ψ(q, h)` satisfies the condition of Definition 3.6, for every representative of its angle. -/
lemma isZDFor_psiT (hd0 : 0 < d) (q : StdMaps D o)
    {h : (D.X.Punct → Tgt N) × (D.Y.Punct → Tgt N)} (hh : h ∈ diskMaps N hd hk D) {x : D.X.Dec}
    {y : D.Y.Dec} (hxy : q.1.2.1 = ang x y) : IsZDFor o hd hk (psiT q.1 h) x y := by
  obtain ⟨γ, hγ, cx, cy, hq⟩ := exists_isStdFor q hxy
  have hX : IsOrbitClass o hd hk (fun p : HalfP => (psiT q.1 h).1 (sigmaP x p)) γ cx := by
    have e : (fun p : HalfP => (psiT q.1 h).1 (sigmaP x p) - orbitCyl o.T o.k γ cx p.1 p.2) =
        fun p => h.1 (sigmaP x p) := funext fun p => by
      rw [← hq.fst p]; exact add_sub_cancel_left _ _
    rw [IsOrbitClass, e]; exact hh.1 x
  have hY : IsOrbitClass o hd hk (fun p : HalfN => (psiT q.1 h).2.2 (sigmaN y p)) γ cy := by
    have e : (fun p : HalfN => (psiT q.1 h).2.2 (sigmaN y p) - orbitCyl o.T o.k γ cy p.1 p.2) =
        fun p => h.2 (sigmaN y p) := funext fun p => by
      rw [← hq.snd p]; exact add_sub_cancel_left _ _
    rw [IsOrbitClass, e]; exact hh.2 y
  exact ⟨hxy, ⟨γ, hγ, cx, hX⟩, ⟨γ, hγ, cy, hY⟩, _, hX.tendsto hd0 0 tendsto_abs_Ici,
    hY.tendsto hd0 0 tendsto_abs_Iic⟩

/-- **`Ψ` is onto.** -/
lemma exists_psiT (hd0 : 0 < d) {u : Triple D (RN N)} (hu : IsZD o hd hk u) :
    ∃ q : StdMaps D o, ∃ h ∈ diskMaps N hd hk D, psiT q.1 h = u := by
  obtain ⟨x, y, hang, ⟨γ, hγ, cx, hX⟩, ⟨γ', hγ', cy, hY⟩, p, h1, h2⟩ := hu
  have := atTop_Ici_neBot
  have := atBot_Iic_neBot
  have e1 := tendsto_nhds_unique h1 (hX.tendsto hd0 0 tendsto_abs_Ici)
  have e2 := tendsto_nhds_unique h2 (hY.tendsto hd0 0 tendsto_abs_Iic)
  obtain ⟨θ, rfl⟩ := o.exists_shift hγ hγ'
  have hθ : (0 : S1) = 0 + θ := by
    refine (o.isLoopEmbedding hγ).inj ?_
    have := e1.symm.trans e2
    simpa only [smul_zero, shiftLoop_apply] using this
  rw [zero_add] at hθ
  subst hθ
  rw [shiftLoop_zero] at hY
  let q : StdMaps D o := phi D hγ (cx, x, cy, y)
  have hq : IsStdFor o q.1 γ cx x cy y := isStdFor_stdTriple γ (cx, x, cy, y)
  refine ⟨q, (u.1 - q.1.1, u.2.2 - q.1.2.2), (mem_diskMaps_iff x y).2 ⟨?_, ?_⟩, ?_⟩
  · have e : (fun p => (u.1 - q.1.1) (sigmaP x p)) =
        fun p : HalfP => u.1 (sigmaP x p) - orbitCyl o.T o.k γ cx p.1 p.2 := funext fun p => by
      rw [← hq.fst p]; rfl
    change (fun p => (u.1 - q.1.1) (sigmaP x p)) ∈ _
    rw [e]; exact hX
  · have e : (fun p => (u.2.2 - q.1.2.2) (sigmaN y p)) =
        fun p : HalfN => u.2.2 (sigmaN y p) - orbitCyl o.T o.k γ cy p.1 p.2 := funext fun p => by
      rw [← hq.snd p]; rfl
    change (fun p => (u.2.2 - q.1.2.2) (sigmaN y p)) ∈ _
    rw [e]; exact hY
  · exact Prod.ext (add_sub_cancel _ _) (Prod.ext hang.symm (add_sub_cancel _ _))

/-- **`Ψ` is injective.** -/
lemma psiT_inj (hd0 : 0 < d) {q q' : StdMaps D o}
    {h h' : (D.X.Punct → Tgt N) × (D.Y.Punct → Tgt N)} (hh : h ∈ diskMaps N hd hk D)
    (hh' : h' ∈ diskMaps N hd hk D) (e : psiT q.1 h = psiT q'.1 h') : q = q' ∧ h = h' := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, q.1.2.1 = ang x y := by
    obtain ⟨q, γ, hγ, cx, x, cy, y, hq⟩ := q
    exact ⟨x, y, hq.angle⟩
  have ea : (psiT q.1 h).2.1 = (psiT q'.1 h').2.1 := by rw [e]
  change q.1.2.1 = q'.1.2.1 at ea
  obtain ⟨γ, hγ, cx, cy, hq⟩ := exists_isStdFor q hxy
  obtain ⟨γ', hγ', cx', cy', hq'⟩ := exists_isStdFor q' (ea.symm.trans hxy)
  have e1 : (psiT q.1 h).1 = (psiT q'.1 h').1 := by rw [e]
  change q.1.1 + h.1 = q'.1.1 + h'.1 at e1
  have e2 : (psiT q.1 h).2.2 = (psiT q'.1 h').2.2 := by rw [e]
  change q.1.2.2 + h.2 = q'.1.2.2 + h'.2 at e2
  have hm := sub_mem hh' hh
  have k1 : ∀ p : HalfP, (h' - h).1 (sigmaP x p) =
      orbitCyl o.T o.k γ cx p.1 p.2 - orbitCyl o.T o.k γ' cx' p.1 p.2 := fun p => by
    rw [← hq.fst p, ← hq'.fst p]
    have := congrFun e1 (sigmaP x p)
    simp only [Pi.add_apply] at this
    change h'.1 _ - h.1 _ = _
    rw [sub_eq_sub_iff_add_eq_add, add_comm, ← this, add_comm]
  have k2 : ∀ p : HalfN, (h' - h).2 (sigmaN y p) =
      orbitCyl o.T o.k γ cy p.1 p.2 - orbitCyl o.T o.k γ' cy' p.1 p.2 := fun p => by
    rw [← hq.snd p, ← hq'.snd p]
    have := congrFun e2 (sigmaN y p)
    simp only [Pi.add_apply] at this
    change h'.2 _ - h.2 _ = _
    rw [sub_eq_sub_iff_add_eq_add, add_comm, ← this, add_comm]
  have z1 := eq_zero_of_indepV halfPos hd0 (hm.1 x) fun s s' t => by
    simp only [k1, orbitCyl, Prod.mk_sub_mk, add_sub_add_left_eq_sub]
  have z2 := eq_zero_of_indepV halfNeg hd0 (hm.2 y) fun s s' t => by
    simp only [k2, orbitCyl, Prod.mk_sub_mk, add_sub_add_left_eq_sub]
  have w1 : h'.1 = h.1 := funext fun z => by
    obtain ⟨p, rfl⟩ := (sigmaP x).surjective z
    exact sub_eq_zero.1 (congrFun z1 p)
  have w2 : h'.2 = h.2 := funext fun z => by
    obtain ⟨p, rfl⟩ := (sigmaN y).surjective z
    exact sub_eq_zero.1 (congrFun z2 p)
  rw [w1] at e1
  rw [w2] at e2
  exact ⟨Subtype.ext (Prod.ext (add_right_cancel e1) (Prod.ext ea (add_right_cancel e2))),
    (Prod.ext w1 w2).symm⟩

/-- **The condition of Definition 3.6 holds for all representatives of the angle** if it holds for
one. -/
theorem IsZD.of_angle (hd0 : 0 < d) {u : Triple D (RN N)} (hu : IsZD o hd hk u) {x : D.X.Dec}
    {y : D.Y.Dec} (hxy : u.2.1 = ang x y) : IsZDFor o hd hk u x y := by
  obtain ⟨q, h, hh, rfl⟩ := exists_psiT hd0 hu
  exact isZDFor_psiT hd0 q hh hxy

/-- **Lemma 3.7**: `(q, h) ↦ (q^x + h^x, [x̂, ŷ], q^y + h^y)` is a bijection from `S_γ × H^{k,d}(D, ℝ × ℝᴺ)` onto
the set `Z_D^{k,d}(ℝ × ℝᴺ, γ)`, for `d > 0`.  The source has `(k, d) = (3, δ₀)`. -/
theorem lemma_3_7 (D : DiskPair) (o : OrbitRN N) (hd0 : 0 < d) :
    BijOn (fun p : StdMaps D o × ((D.X.Punct → Tgt N) × (D.Y.Punct → Tgt N)) => psiT p.1.1 p.2)
      (univ ×ˢ (diskMaps N hd hk D : Set _)) {u | IsZD o hd hk u} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨q, h⟩ ⟨-, hh⟩
    obtain ⟨x, y, hxy⟩ : ∃ x y, q.1.2.1 = ang x y := by
      obtain ⟨q, γ, hγ, cx, x, cy, y, hq⟩ := q
      exact ⟨x, y, hq.angle⟩
    exact ⟨x, y, isZDFor_psiT hd0 q hh hxy⟩
  · rintro ⟨q, h⟩ ⟨-, hh⟩ ⟨q', h'⟩ ⟨-, hh'⟩ e
    obtain ⟨h1, h2⟩ := psiT_inj hd0 hh hh' e
    exact Prod.ext h1 h2
  · intro u hu
    obtain ⟨q, h, hh, e⟩ := exists_psiT hd0 hu
    exact ⟨(q, h), ⟨mem_univ _, hh⟩, e⟩

/-- **The regularity of `Ψ(q, h)` is the regularity of `h`**: for `h ∈ H^{k,d}(D, ℝ × ℝᴺ)`, `Ψ(q, h)` is in the
set `Z_D^{k',d'}` if and only if `h ∈ H^{k',d'}(D, ℝ × ℝᴺ)`, for `k ≤ k'`, `0 < d ≤ d'`. -/
theorem isZD_psiT_iff (hd0 : 0 < d) {d' : ℝ} (hd' : 0 ≤ d') {k' : ℕ} (hk' : 2 ≤ k')
    (hkk : k ≤ k') (hdd : d ≤ d') (q : StdMaps D o)
    {h : (D.X.Punct → Tgt N) × (D.Y.Punct → Tgt N)} (hh : h ∈ diskMaps N hd hk D) :
    IsZD o hd' hk' (psiT q.1 h) ↔ h ∈ diskMaps N hd' hk' D := by
  constructor
  · intro H
    obtain ⟨q', h', hh', e⟩ := exists_psiT (hd0.trans_le hdd) H
    obtain ⟨-, rfl⟩ := psiT_inj hd0 (diskMaps_mono hd' hk' hkk hdd hh') hh e
    exact hh'
  · intro H
    exact ((lemma_3_7 D o (hd := hd') (hk := hk') (hd0.trans_le hdd)).mapsTo
      (show (q, h) ∈ univ ×ˢ _ from ⟨mem_univ _, H⟩))

end ZD

/-! ## 4. `Z_D` for a weighted orbit -/

/-- **Weighted periodic orbits in `ℝᴺ`.** -/
abbrev WOrbitRN (N : ℕ) := WeightedOrbit 𝓘(ℝ, RN N) (RN N)

section Weighted

variable (D : DiskPair) (o : WOrbitRN N)

/-- The space `H^{3,δ₀}(D, ℝ × ℝᴺ)`. -/
abbrev diskMaps₀ : Submodule ℝ ((D.X.Punct → Tgt N) × (D.Y.Punct → Tgt N)) :=
  diskMaps N o.δ_pos.le (by norm_num : 2 ≤ 3) D

/-- **The set `Z_D^{3,δ₀}(ℝ × ℝᴺ, γ̄)`** (Definition 3.6). -/
def ZD : Type := {u : Triple D (RN N) // IsZD o.toEmbeddedOrbit o.δ_pos.le (by norm_num : 2 ≤ 3) u}

variable {D o}

/-- **The map `Ψ : S_γ × H^{3,δ₀}(D, ℝ × ℝᴺ) → Z_D`** of Lemma 3.7. -/
def psi (p : StdMaps D o.toEmbeddedOrbit × diskMaps₀ D o) : ZD D o :=
  ⟨psiT p.1.1 p.2.1, (lemma_3_7 D o.toEmbeddedOrbit o.δ_pos).mapsTo
    (show (p.1, p.2.1) ∈ univ ×ˢ _ from ⟨mem_univ _, p.2.2⟩)⟩

variable (D o) in
/-- **Lemma 3.7** for `(3, δ₀)`, as an equivalence. -/
def psiEquiv : StdMaps D o.toEmbeddedOrbit × diskMaps₀ D o ≃ ZD D o :=
  Equiv.ofBijective psi ⟨by
      rintro ⟨q, h⟩ ⟨q', h'⟩ e
      obtain ⟨h1, h2⟩ := psiT_inj o.δ_pos h.2 h'.2 (congrArg Subtype.val e)
      exact Prod.ext h1 (Subtype.ext h2), by
      rintro ⟨u, hu⟩
      obtain ⟨q, h, hh, e⟩ := exists_psiT o.δ_pos hu
      exact ⟨(q, ⟨h, hh⟩), Subtype.ext e⟩⟩

@[simp] lemma psiEquiv_apply (p : StdMaps D o.toEmbeddedOrbit × diskMaps₀ D o) :
    psiEquiv D o p = psi p := rfl

end Weighted

end SFT
