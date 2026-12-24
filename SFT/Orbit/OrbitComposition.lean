import SFT.Orbit.OrbitCover
import SFT.Orbit.ParamComposition

/-!
# Composition of the maps of class `H^{3,δ}` with a smooth map, along a periodic orbit

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), the analytic part of Proposition 3.9, and
Proposition D.2.

* `SscSmooth N`: `N : E → F` is sc-smooth and of class `C^∞` on every level (the source: ssc-smooth).
  `SscSmooth.comp`, `SscSmooth.pair`, `ScOperator.sscSmooth`, `sscSmooth_const`.
* `exists_compHalf`: for a smooth family of loops `w(p, t)` and smooth `Φ_j(p, z)`, the map
  `(p, h) ↦ Φ_j(p, w(p, t) + h(s, t)) - Φ_j(p, w(p, t))` on the continuous functions on `J × S¹`.
* `tmap f = Id × f : ℝ × ℝᴺ → ℝ × ℝᴹ`.
* **`exists_orbitComp`**: for a smooth map `f : ℝᴺ → ℝᴹ` and a smooth loop `γ₀` there is an ssc-smooth map
  `G : ℝ⁴ ⊕ H^{3,δ}(D, ℝ × ℝᴺ) → H^{3,δ}(D, ℝ × ℝᴹ)` with
  `G(p, h)^x(s,t) = (Id × f)((0, γ₀(kt + m)) + h^x(s,t)) - (Id × f)(0, γ₀(kt + m))` and the same formula on `ℝ⁻ × S¹`,
  with the phase `m + kϑ`.
* **`IsOrbitClass.map`** (Proposition D.2): `(Id × f) ∘ v` is of class `H^{k,d}_{f∘γ}` if `v` is of class
  `H^{k,d}_γ`, for every `k ≥ 2`, `d ≥ 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair
open SFT.Orbit (SobModel Nem)

/-! ## 1. ssc-smooth maps -/

section Ssc

variable {E F G : ScBanach}

/-- **ssc-smooth maps** between sc-Banach spaces: sc-smooth, and `C^∞` on every level. -/
structure SscSmooth (N : E 0 → F 0) : Prop where
  scSmooth : IsScSmooth (E := E) (F := F) univ N
  level : ∀ m, ContDiff ℝ ∞ (levelMap (E := E) (F := F) N m)

lemma SscSmooth.isScSmoothMap {N : E 0 → F 0} (h : SscSmooth N) :
    (scPolyfold E).IsScSmoothMap (scPolyfold F) N := isScSmoothMap_of_isScSmooth h.scSmooth

lemma SscSmooth.isSc0 {N : E 0 → F 0} (h : SscSmooth N) : IsSc0 E F univ N :=
  h.scSmooth.isSc1.isSc0

lemma mem_lvlSet_univ {m : ℕ} (x : E m) : x ∈ E.lvlSet univ m := mem_univ (E.toBase m x)

lemma SscSmooth.comp {N : E 0 → F 0} {N' : F 0 → G 0} (h' : SscSmooth N') (h : SscSmooth N) :
    SscSmooth (E := E) (F := G) (N' ∘ N) where
  scSmooth := IsScSmooth.comp (isScDomain_univ E) (isScDomain_univ F) h'.scSmooth h.scSmooth
    (mapsTo_univ _ _)
  level m := by
    have e : levelMap (E := E) (F := G) (N' ∘ N) m =
        levelMap (E := F) (F := G) N' m ∘ levelMap (E := E) (F := F) N m := funext fun x =>
      IsSc0.levelMap_comp h'.isSc0 h.isSc0 (mapsTo_univ _ _) (mem_lvlSet_univ x)
    rw [e]
    exact (h'.level m).comp (h.level m)

lemma SscSmooth.pair {N : E 0 → F 0} {N' : E 0 → G 0} (h : SscSmooth N) (h' : SscSmooth N') :
    SscSmooth (E := E) (F := F.prod G) (fun x => (N x, N' x)) where
  scSmooth := IsScSmooth.scPair (isScDomain_univ E) h.scSmooth h'.scSmooth
  level m := by
    have e : levelMap (E := E) (F := F.prod G) (fun x => (N x, N' x)) m =
        fun x => (levelMap (E := E) (F := F) N m x, levelMap (E := E) (F := G) N' m x) :=
      funext fun x => IsSc0.levelMap_scPair h.isSc0 h'.isSc0 (mem_lvlSet_univ x)
    rw [e]
    exact (h.level m).prodMk (h'.level m)

/-- An sc-operator is ssc-smooth. -/
lemma sscSmooth_op (T : ScOperator E F) : SscSmooth (T 0) where
  scSmooth := T.isScSmooth (isScDomain_univ E)
  level m := by
    have e : levelMap (E := E) (F := F) (T 0) m = T m := funext fun x =>
      levelMap_eq_of_toBase_eq (T.toBase_comm m x)
    rw [e]
    exact (T m).contDiff

/-- A `C^∞` map between finite-dimensional spaces is ssc-smooth. -/
lemma sscSmooth_const {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {f : V → W}
    (hf : ContDiff ℝ ∞ f) : SscSmooth (E := ScBanach.const V) (F := ScBanach.const W) f where
  scSmooth := IsScSmooth.of_contDiffOn_finiteDimensional (V := W)
    (isScDomain_univ (ScBanach.const V)) hf.contDiffOn
  level m := by
    have e : levelMap (E := ScBanach.const V) (F := ScBanach.const W) f m = f := funext fun x =>
      levelMap_eq_of_toBase_eq (by rw [ScBanach.const_toBase, ScBanach.const_toBase])
    rw [e]
    exact hf

end Ssc

/-! ## 2. Composition on a half-cylinder -/

section Half

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ι κ : Type} [Fintype ι] [Fintype κ] {I J : Set ℝ} (hI : HalfSet I J) (hmI : MeasurableSet I)
  (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hI hℓ in
/-- **Composition with parameters** for the continuous functions on `J × S¹`: `w(p, ·)` is a smooth
family of loops, and `Φ_j(p, z)` is smooth. -/
theorem exists_compHalf {Φ : κ → P × (ι → ℝ) → ℝ} (hΦ : ∀ j, ContDiff ℝ ∞ (Φ j))
    {w : P → S1 → ι → ℝ} (hw : ContDiff ℝ ∞ fun x : P × ℝ => w x.1 (x.2 : S1)) :
    ∃ G : ((ScBanach.const P).prod (finPiSc fun _ : ι => Neck.scRestrOff ℓ δ h0 hmono I hmI)) 0 →
        (finPiSc fun _ : κ => Neck.scRestrOff ℓ δ h0 hmono I hmI) 0,
      SscSmooth G ∧ ∀ (p : P) (h : ι → Neck.scRestrOff ℓ δ h0 hmono I hmI 0) (j : κ) (z : J × S1),
        fnC J (SobModel.restr ℓ δ h0 hmono I hmI) (m := 0) hℓ (G (p, h) j) z =
          Φ j (p, w p z.2 + fun i => fnC J (SobModel.restr ℓ δ h0 hmono I hmI) (m := 0) hℓ (h i) z) -
            Φ j (p, w p z.2) := by
  set M := SobModel.restr ℓ δ h0 hmono I hmI
  have hk : 2 ≤ M.k 0 := hℓ
  have hN : ∀ j, Nem fun x : P × ℝ × (ι → ℝ) =>
      Φ j (x.1, w x.1 (x.2.1 : S1) + x.2.2) - Φ j (x.1, w x.1 (x.2.1 : S1)) := fun j =>
    SFT.Orbit.nem_diff (hΦ j) (w := fun x => w x.1 (x.2 : S1)) hw fun p t =>
      congrArg (w p) (AddCircle.coe_add_period (1 : ℝ) t)
  obtain ⟨G, h1, h2, h3⟩ := SFT.Orbit.composition_restr ℓ δ h0 hmono I hmI hℓ hN
  refine ⟨G, ⟨h1, h2⟩, fun p h j => ?_⟩
  have hc : ∀ u : Neck.scRestrOff ℓ δ h0 hmono I hmI 0, Continuous (fnC J M (m := 0) hk u) :=
    fun u => continuous_restrC _ hk (M.lift u)
  have hwc : Continuous (w p) := by
    have h4 : Continuous fun t : ℝ => w p (t : S1) :=
      hw.continuous.comp (Continuous.prodMk_right p)
    exact QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 h4
  refine congrFun (hI.eq_of_ae (hc _) ?_ ?_)
  · have h5 : Continuous fun z : J × S1 => w p z.2 := hwc.comp continuous_snd
    have h6 : Continuous fun z : J × S1 => fun i => fnC J M (m := 0) hk (h i) z :=
      continuous_pi fun i => hc (h i)
    exact ((hΦ j).continuous.comp (continuous_const.prodMk (h5.add h6))).sub
      ((hΦ j).continuous.comp (continuous_const.prodMk h5))
  · have key : ∀ u : Neck.scRestrOff ℓ δ h0 hmono I hmI 0, ∀ᵐ y ∂cyl, ∀ hy : y.1 ∈ I,
        M.fn (m := 0) u y = fnC J M (m := 0) hk u (⟨y.1, hI.sub hy⟩, (y.2 : S1)) := fun u =>
      (repC_ae hk (M.lift u)).mono fun y hy _ => hy
    filter_upwards [h3 p h j, key (G (p, h) j), ae_all_iff.2 fun i => key (h i)] with y e1 e2 e3 hy
    refine (e2 hy).symm.trans ((e1 hy).trans ?_)
    exact congrArg (fun a : ι → ℝ => Φ j (p, w p (y.2 : S1) + a) - Φ j (p, w p (y.2 : S1)))
      (funext fun i => e3 i hy)

end Half

/-! ## 3. Composition with `Id × f` -/

section Orbit

variable {N M : ℕ}

/-- **The map `f̃ = Id × f`** on `ℝ × ℝᴺ`. -/
def tmap {A B : Type*} (f : A → B) (p : ℝ × A) : ℝ × B := (p.1, f p.2)

@[simp] lemma tmap_fst {A B : Type*} (f : A → B) (p : ℝ × A) : (tmap f p).1 = p.1 := rfl

@[simp] lemma tmap_snd {A B : Type*} (f : A → B) (p : ℝ × A) : (tmap f p).2 = f p.2 := rfl

@[simp] lemma tmap_id {A : Type*} : tmap (id : A → A) = id := rfl

lemma tmap_comp {A B C : Type*} (g : B → C) (f : A → B) : tmap (g ∘ f) = tmap g ∘ tmap f := rfl

/-- `f̃` is equivariant for the translations of the first factor. -/
lemma tmap_translate (f : RN N → RN M) (c : ℝ) (q : RN N) (v : Tgt N) :
    tmap f ((c, q) + v) = (c, 0) + tmap f ((0, q) + v) := by
  refine Prod.ext ?_ ?_ <;> simp [tmap, add_comm]

lemma contDiff_ofCrd : ContDiff ℝ ∞ (ofCrd (N := N)) := by
  refine ContDiff.prodMk (contDiff_apply ℝ ℝ none) ?_
  exact (PiLp.contDiff_toLp).comp (contDiff_pi.2 fun i => contDiff_apply ℝ ℝ (some i))

lemma contDiff_crd (i : Option (Fin N)) : ContDiff ℝ ∞ (crd (N := N) i) := by
  cases i with
  | none => exact contDiff_fst
  | some i => exact (contDiff_apply ℝ ℝ i).comp (PiLp.contDiff_ofLp.comp contDiff_snd)

/-- The function `Φ_j(z) = (f̃(z))_j` in coordinates. -/
def tmapCrd (f : RN N → RN M) (j : Option (Fin M)) (z : Option (Fin N) → ℝ) : ℝ :=
  crd j (tmap f (ofCrd z))

lemma contDiff_tmapCrd {f : RN N → RN M} (hf : ContDiff ℝ ∞ f) (j : Option (Fin M)) :
    ContDiff ℝ ∞ (tmapCrd f j) := by
  have h : ContDiff ℝ ∞ (tmap f) := contDiff_fst.prodMk (hf.comp contDiff_snd)
  exact (contDiff_crd j).comp (h.comp contDiff_ofCrd)

/-- The coordinates of `(0, q)`. -/
def loopCrd (q : RN N) : Option (Fin N) → ℝ := fun i => crd i ((0, q) : Tgt N)

lemma ofCrd_loopCrd_add (q : RN N) (a : Option (Fin N) → ℝ) :
    ofCrd (loopCrd q + a) = ((0, q) : Tgt N) + ofCrd a := crd_ext fun i => by
  rw [crd_add, crd_ofCrd, crd_ofCrd]; rfl

lemma ofCrd_loopCrd (q : RN N) : ofCrd (loopCrd q) = ((0, q) : Tgt N) :=
  crd_ext fun i => crd_ofCrd _ i

/-- The loops `t ↦ (0, γ₀(kt + φ(p)))` depend smoothly on `p`. -/
lemma contDiff_loops {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {γ₀ : S1 → RN N}
    (hγ : ContDiff ℝ ∞ fun t : ℝ => γ₀ t) (k : ℕ) {φ : P → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ fun x : P × ℝ => loopCrd (γ₀ (k • (x.2 : S1) + (φ x.1 : S1))) := by
  have e : (fun x : P × ℝ => loopCrd (γ₀ (k • (x.2 : S1) + (φ x.1 : S1)))) =
      fun x : P × ℝ => loopCrd ((fun t : ℝ => γ₀ t) (k * x.2 + φ x.1)) := funext fun x => by
    rw [← AddCircle.coe_nsmul, ← AddCircle.coe_add, nsmul_eq_mul]
  rw [e]
  have h1 : ContDiff ℝ ∞ fun x : P × ℝ => (fun t : ℝ => γ₀ t) (k * x.2 + φ x.1) :=
    hγ.comp ((contDiff_const.mul contDiff_snd).add (hφ.comp contDiff_fst))
  exact contDiff_pi.2 fun i => (contDiff_crd i).comp (contDiff_const.prodMk h1)

/-- **Composition with `f̃ = Id × f` along a periodic orbit.** -/
theorem exists_orbitComp {f : RN N → RN M} (hf : ContDiff ℝ ∞ f) {γ₀ : S1 → RN N}
    (hγ : ContDiff ℝ ∞ fun t : ℝ => γ₀ t) (k : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ∃ G : ((ScBanach.const Par4).prod (orbitSc N δ h0 hmono)) 0 → (orbitSc M δ h0 hmono) 0,
      SscSmooth G ∧ ∀ (p : Par4) (h : (orbitSc N δ h0 hmono) 0),
        (∀ z : HalfP, valP (G (p, h)) z =
          tmap f ((0, γ₀ (k • z.2 + (p.2.2.1 : S1))) + valP h z) -
            tmap f (0, γ₀ (k • z.2 + (p.2.2.1 : S1)))) ∧
        (∀ z : HalfN, valN (G (p, h)) z =
          tmap f ((0, γ₀ (k • z.2 + (p.2.2.1 : S1) + k • (p.2.2.2 : S1))) + valN h z) -
            tmap f (0, γ₀ (k • z.2 + (p.2.2.1 : S1) + k • (p.2.2.2 : S1)))) := by
  have hΦ : ∀ j : Option (Fin M), ContDiff ℝ ∞ fun x : Par4 × (Option (Fin N) → ℝ) =>
      tmapCrd f j x.2 := fun j => (contDiff_tmapCrd hf j).comp contDiff_snd
  have w1 := contDiff_loops (P := Par4) hγ k (φ := fun p => p.2.2.1)
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have w2 := contDiff_loops (P := Par4) hγ k (φ := fun p => p.2.2.1 + k * p.2.2.2)
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).add
      (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
  obtain ⟨G₁, hG₁, v₁⟩ := exists_compHalf halfPos measurableSet_Ioi 3 (by norm_num) δ h0 hmono hΦ
    (w := fun p t => loopCrd (γ₀ (k • t + (p.2.2.1 : S1)))) w1
  obtain ⟨G₂, hG₂, v₂⟩ := exists_compHalf halfNeg measurableSet_Iio 3 (by norm_num) δ h0 hmono hΦ
    (w := fun p t => loopCrd (γ₀ (k • t + ((p.2.2.1 + k * p.2.2.2 : ℝ) : S1)))) w2
  let A := scHalfPosOff 3 δ h0 hmono
  let B := scHalfNegOff 3 δ h0 hmono
  let π₁ : ScOperator (orbitSc N δ h0 hmono) (vecSc (Option (Fin N)) A) :=
    piOp fun i => (fstSc A B).comp (projOp (fun _ => scFHat 3 δ h0 hmono) i)
  let π₂ : ScOperator (orbitSc N δ h0 hmono) (vecSc (Option (Fin N)) B) :=
    piOp fun i => (sndSc A B).comp (projOp (fun _ => scFHat 3 δ h0 hmono) i)
  let τ : ScOperator ((vecSc (Option (Fin M)) A).prod (vecSc (Option (Fin M)) B))
      (orbitSc M δ h0 hmono) :=
    piOp fun i => pairOp ((projOp (fun _ => A) i).comp (fstSc _ _))
      ((projOp (fun _ => B) i).comp (sndSc _ _))
  let E := (ScBanach.const Par4).prod (orbitSc N δ h0 hmono)
  have p1 : SscSmooth (E := E) (F := ScBanach.const Par4) fun x => x.1 := sscSmooth_op (fstSc _ _)
  have q1 : SscSmooth (E := E) (F := vecSc (Option (Fin N)) A) fun x => π₁ 0 x.2 :=
    sscSmooth_op (π₁.comp (sndSc _ _))
  have q2 : SscSmooth (E := E) (F := vecSc (Option (Fin N)) B) fun x => π₂ 0 x.2 :=
    sscSmooth_op (π₂.comp (sndSc _ _))
  refine ⟨fun x => τ 0 (G₁ (x.1, π₁ 0 x.2), G₂ (x.1, π₂ 0 x.2)), ?_, fun p h => ⟨fun z => ?_, fun z => ?_⟩⟩
  · exact (sscSmooth_op τ).comp ((hG₁.comp (p1.pair q1)).pair (hG₂.comp (p1.pair q2)))
  · refine crd_ext fun j => ?_
    refine (crd_ofCrd _ j).trans ((v₁ p (π₁ 0 h) j z).trans ?_)
    simp only [tmapCrd, ofCrd_loopCrd_add, ofCrd_loopCrd, crd_sub]
    rfl
  · refine crd_ext fun j => ?_
    refine (crd_ofCrd _ j).trans ((v₂ p (π₂ 0 h) j z).trans ?_)
    have e : ((p.2.2.1 + k * p.2.2.2 : ℝ) : S1) = (p.2.2.1 : S1) + k • (p.2.2.2 : S1) := by
      rw [AddCircle.coe_add, ← nsmul_eq_mul, AddCircle.coe_nsmul]
    simp only [tmapCrd, ofCrd_loopCrd_add, ofCrd_loopCrd, crd_sub, e, ← add_assoc]
    rfl

/-! ## 4. The classes `H^{k,d}_γ` -/

/-- The composition of maps of class `H^{k,d}` along a smooth loop is of class `H^{k,d}`. -/
theorem halfMapsV_comp {I J : Set ℝ} (hI : HalfSet I J) (hmI : MeasurableSet I) {d : ℝ} (hd : 0 ≤ d)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {f : RN N → RN M} (hf : ContDiff ℝ ∞ f) {γ : S1 → RN N}
    (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (k : ℕ) {v : J × S1 → Tgt N}
    (hv : v ∈ halfMapsV N J hd hℓ) :
    (fun z => tmap f ((0, γ (k • z.2)) + v z) - tmap f (0, γ (k • z.2))) ∈
      halfMapsV M J hd hℓ := by
  let δ : ℕ → ℝ := fun m => d + m
  have h0 : 0 ≤ δ 0 := by simpa [δ] using hd
  have hmono : StrictMono δ := fun a b h => by
    have : (a : ℝ) < b := by exact_mod_cast h
    simpa [δ] using this
  have hδ0 : δ 0 = d := by simp [δ]
  have hℓ0 : 2 ≤ ℓ + 0 := hℓ
  have hcl : ∀ v : J × S1 → ℝ, v ∈ halfMaps J hd hℓ ↔
      v ∈ halfMaps J (Neck.δ_nonneg δ h0 hmono 0) hℓ0 := fun v =>
    ⟨fun h => halfMaps_mono hI _ _ le_rfl hδ0.le h, fun h => halfMaps_mono hI _ _ le_rfl hδ0.ge h⟩
  let R := SobModel.restr ℓ δ h0 hmono I hmI
  obtain ⟨G, -, hG⟩ := exists_compHalf (P := ℝ) hI hmI ℓ hℓ δ h0 hmono
    (Φ := fun (j : Option (Fin M)) (x : ℝ × (Option (Fin N) → ℝ)) => tmapCrd f j x.2)
    (fun j => (contDiff_tmapCrd hf j).comp contDiff_snd)
    (w := fun p t => loopCrd (γ (k • t + (p : S1))))
    (contDiff_loops (P := ℝ) hγ k (φ := fun p => p) contDiff_id)
  let h : Option (Fin N) → Neck.scRestrOff ℓ δ h0 hmono I hmI 0 := fun i =>
    (fnEquiv R hI 0 hℓ0).symm ⟨_, (hcl _).1 (hv i)⟩
  have hh : ∀ i z, fnC J R (m := 0) hℓ0 (h i) z = crd i (v z) := fun i z =>
    congrFun (congrArg Subtype.val ((fnEquiv R hI 0 hℓ0).apply_symm_apply
      ⟨_, (hcl _).1 (hv i)⟩)) z
  intro j
  refine (hcl _).2 ?_
  have e : (fun z => crd j (tmap f ((0, γ (k • z.2)) + v z) - tmap f (0, γ (k • z.2)))) =
      fnC J R (m := 0) hℓ0 (G (0, h) j) := funext fun z => by
    refine Eq.trans ?_ (hG 0 h j z).symm
    have e1 : (fun i => fnC J R (m := 0) hℓ0 (h i) z) = fun i => crd i (v z) :=
      funext fun i => hh i z
    have e2 : ((0 : ℝ) : S1) = 0 := rfl
    change _ = tmapCrd f j (_ + fun i => fnC J R (m := 0) hℓ0 (h i) z) - _
    rw [e1]
    simp only [tmapCrd, ofCrd_loopCrd_add, ofCrd_loopCrd, crd_sub, ofCrd_crd, e2, add_zero]
  rw [e]
  exact (fnEquiv R hI 0 hℓ0 (G (0, h) j)).2

/-- **Proposition D.2**: if `v : J × S¹ → ℝ × ℝᴺ` is of class `H^{k,d}_γ` with constant `c`, then `(Id × f) ∘ v` is of
class `H^{k,d}_{f∘γ}` with the same constant. -/
theorem IsOrbitClass.map {I J : Set ℝ} (hI : HalfSet I J) (hmI : MeasurableSet I) {d : ℝ}
    (hd : 0 ≤ d) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {o : OrbitRN N} {o' : OrbitRN M} (hT : o'.T = o.T)
    (hk : o'.k = o.k) {f : RN N → RN M} (hf : ContDiff ℝ ∞ f) {γ : S1 → RN N}
    (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) {v : J × S1 → Tgt N} {c : ℝ}
    (hv : IsOrbitClass o hd hℓ v γ c) : IsOrbitClass o' hd hℓ (tmap f ∘ v) (f ∘ γ) c := by
  have h := halfMapsV_comp hI hmI hd hℓ hf hγ o.k hv
  refine (congrArg (· ∈ halfMapsV M J hd hℓ) (funext fun z => ?_)).mp h
  refine Prod.ext ?_ ?_
  · simp [orbitCyl, hT]
  · simp [orbitCyl, hk]

end Orbit

end SFT
