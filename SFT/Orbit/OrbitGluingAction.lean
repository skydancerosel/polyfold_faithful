import SFT.Orbit.CoretractionInterior
import SFT.Orbit.OrbitSpaceAction

/-!
# The actions of `ℝ` and of the automorphisms on `Y`, and the equivariance of `⊕̄`

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 3.1, Definition 3.19 and Lemma 3.21 (the
algebraic part); blueprint 7.5.

* `zdC_eq`: `zdC u = c^y - c^x` in terms of `cX`, `cY`.
* `vadd_mem_vSet_iff`, `smul_mem_vSet_iff`: `V` is invariant under `ℝ` and under `G = Aut(D)`.
* `GluePar` is a `G`-set, `g · (r[x̂, ŷ]) = r[Tg·x̂, Tg·ŷ]`; `aBar_vadd`: `a(r, c ∗ u) = a(r, u)`; `aBar_smul`: `a(r, g · u) = g · a(r, u)`.
* The actions on `Ẋ` and `Y`: `c ∗ (a, w) = (a, c ∗ w)`, `g · (a, w) = (g · a, w ∘ g⁻¹)`.
* **`glueBar_vadd`**, **`glueBar_smul`**: `⊕̄(r, c ∗ u) = c ∗ ⊕̄(r, u)` and `⊕̄(r, g · u) = g · ⊕̄(r, u)` on `V`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β)

/-! ## 1. The set `V` -/

section V

/-- `zdC` is the difference of the constants `cY` and `cX`. -/
lemma zdC_eq (u : ZD D o) : zdC u = cY u - cX u := by
  obtain ⟨⟨p, w⟩, rfl⟩ := orbitCover_surjective o.nonempty_cls.some_mem (Classical.arbitrary D.X.Dec)
    (Classical.arbitrary D.Y.Dec) u
  rw [cX_orbitCover, cY_orbitCover]
  exact zdC_zdLift (o := o) o.nonempty_cls.some_mem _ _ (p, w)

lemma zdC_vadd (c : ℝ) (u : ZD D o) : zdC (c +ᵥ u) = zdC u := by
  rw [zdC_eq, zdC_eq, cX_vadd, cY_vadd]; ring

lemma zdC_smul (g : D.Aut) (u : ZD D o) : zdC (g • u) = zdC u := by
  rw [zdC_eq, zdC_eq, cX_smul, cY_smul]

/-- **`V` is invariant under `ℝ`.** -/
lemma vadd_mem_vSet_iff (c : ℝ) (r : Ico (0 : ℝ) 1) (u : ZD D o) :
    (r, c +ᵥ u) ∈ vSet D o ↔ (r, u) ∈ vSet D o := by
  change ((r : ℝ), zdC (c +ᵥ u)) ∈ lengthDomain o.T ↔ ((r : ℝ), zdC u) ∈ lengthDomain o.T
  rw [zdC_vadd]

/-- **`V` is invariant under the automorphisms.** -/
lemma smul_mem_vSet_iff (g : D.Aut) (r : Ico (0 : ℝ) 1) (u : ZD D o) :
    (r, g • u) ∈ vSet D o ↔ (r, u) ∈ vSet D o := by
  change ((r : ℝ), zdC (g • u)) ∈ lengthDomain o.T ↔ ((r : ℝ), zdC u) ∈ lengthDomain o.T
  rw [zdC_smul]

end V

/-! ## 2. The gluing parameters -/

section Par

/-- `g · (r[x̂, ŷ]) = r[Tg·x̂, Tg·ŷ]`. -/
def pushPar (g : D.Aut) : D.GluePar → D.GluePar :=
  Quotient.lift (s := D.gluePairSetoid) (fun p => GluePar.mk p.1 (g • p.2)) (by
    rintro ⟨r, α⟩ ⟨r', α'⟩ ⟨h1, h2⟩
    exact GluePar.mk_eq_mk.2 ⟨h1, h2.imp id fun h => congrArg (g • ·) h⟩)

/-- **The action of the automorphisms on `𝔹_D`.** -/
instance gluePar_mulAction : MulAction D.Aut D.GluePar where
  smul := pushPar
  one_smul a := by
    induction a using GluePar.ind with | h r α =>
    exact congrArg (GluePar.mk r) (one_smul _ α)
  mul_smul g g' a := by
    induction a using GluePar.ind with | h r α =>
    exact congrArg (GluePar.mk r) (mul_smul g g' α)

lemma smul_mk (g : D.Aut) (r : Ico (0 : ℝ) (1 / 4)) (α : D.Angle) :
    g • GluePar.mk r α = GluePar.mk r (g • α) := rfl

@[simp] lemma abs_smul_par (g : D.Aut) (a : D.GluePar) : (g • a).abs = a.abs := by
  induction a using GluePar.ind with | h r α => rfl

lemma abs_ne_zero_of_mem_Z {a : D.GluePar} {z : D.X.Pt × D.Y.Pt} (h : z ∈ Z a) : a.abs ≠ 0 := by
  induction a using GluePar.ind with | h r α => exact h.1

/-- `g(Z_a) = Z_{g·a}`. -/
lemma map_mem_Z_iff (g : D.Aut) {a : D.GluePar} {z : D.X.Pt × D.Y.Pt} :
    (g.1.1 z.1, g.2.1 z.2) ∈ Z (g • a) ↔ z ∈ Z a := by
  by_cases h0 : a.abs = 0
  · constructor
    · intro h
      exact absurd h0 (by rw [← abs_smul_par g]; exact abs_ne_zero_of_mem_Z h)
    · intro h
      exact absurd h0 (abs_ne_zero_of_mem_Z h)
  · induction a using GluePar.ind with | h r α =>
    rw [smul_mk, Z_mk h0, Z_mk h0, ← image_glued]
    exact (g.1.1.injective.prodMap g.2.1.injective).mem_set_image

variable (r : Ico (0 : ℝ) 1) (u : ZD D o)

/-- **`a(r, c ∗ u) = a(r, u)`.** -/
theorem aBar_vadd (c : ℝ) : aBar (r, c +ᵥ u) = aBar (r, u) := by
  by_cases h : (r, u) ∈ vSet D o
  · rw [aBar_of_mem h, aBar_of_mem ((vadd_mem_vSet_iff c r u).2 h)]
    refine GluePar.mk_eq_mk.2 ⟨Subtype.ext ?_, Or.inr rfl⟩
    change orbitRho o.T r (zdC (c +ᵥ u)) = orbitRho o.T r (zdC u)
    rw [zdC_vadd]
  · rw [aBar, aBar, dif_neg h, dif_neg fun h' => h ((vadd_mem_vSet_iff c r u).1 h')]; rfl

/-- **`a(r, g · u) = g · a(r, u)`.** -/
theorem aBar_smul (g : D.Aut) : aBar (r, g • u) = g • aBar (r, u) := by
  by_cases h : (r, u) ∈ vSet D o
  · rw [aBar_of_mem h, aBar_of_mem ((smul_mem_vSet_iff g r u).2 h), smul_mk]
    refine GluePar.mk_eq_mk.2 ⟨Subtype.ext ?_, Or.inr rfl⟩
    change orbitRho o.T r (zdC (g • u)) = orbitRho o.T r (zdC u)
    rw [zdC_smul]
  · rw [aBar, aBar, dif_neg h, dif_neg fun h' => h ((smul_mem_vSet_iff g r u).1 h')]; rfl

end Par

/-! ## 3. The glued maps -/

section Glued

lemma heightX_autPunct (g : D.X.Aut) (z : D.X.Punct) : heightX (autPunct g z) = heightX z := by
  obtain ⟨p, rfl⟩ := (sigmaP (Classical.arbitrary D.X.Dec)).surjective z
  rw [← sigmaP_smul, heightX_sigmaP, heightX_sigmaP]

lemma heightY_autPunct (g : D.Y.Aut) (z : D.Y.Punct) : heightY (autPunct g z) = heightY z := by
  obtain ⟨p, rfl⟩ := (sigmaN (Classical.arbitrary D.Y.Dec)).surjective z
  rw [← sigmaN_smul, heightY_sigmaN, heightY_sigmaN]

include hβ in
/-- `w_{c ∗ u} = c ∗ w_u` on `Z_a`. -/
theorem gluedFun_vadd (c : ℝ) (r : Ico (0 : ℝ) 1) (u : ZD D o) {z : D.X.Pt × D.Y.Pt}
    (h : (r, u) ∈ vPos D o) (hz : z ∈ Z (aBar (r, u))) :
    gluedFun β (r, c +ᵥ u) z = tShift c (gluedFun β (r, u) z) := by
  have ha := abs_aBar_ne h
  let x₀ : D.X.Dec := Classical.arbitrary _
  let y₀ : D.Y.Dec := Classical.arbitrary _
  obtain ⟨p, hp, rfl⟩ := (mem_Z_iff_coord x₀ y₀ ha).1 hz
  rw [gluedFun, gluedFun, aBar_vadd, glueFun_twoPt β ha, glueFun_twoPt β ha]
  have hb := hβ.symm (p.1.1 - expProfile (aBar (r, u)).abs / 2)
  refine Prod.ext ?_ rfl
  change _ * (_ + c) + _ * (_ + c + _) = _ * _ + _ * (_ + _) + c
  linear_combination c * hb

/-- `w_{g · u} ∘ g = w_u`. -/
theorem gluedFun_smul (g : D.Aut) (r : Ico (0 : ℝ) 1) (u : ZD D o) (z : D.X.Pt × D.Y.Pt) :
    gluedFun β (r, g • u) (g.1.1 z.1, g.2.1 z.2) = gluedFun β (r, u) z := by
  rw [gluedFun, gluedFun, aBar_smul]
  by_cases hz : z ∈ Z (aBar (r, u))
  · have hz' := (map_mem_Z_iff g).2 hz
    rw [glueFun, glueFun, dif_pos hz, dif_pos hz', abs_smul_par]
    have h1 := ne_pt_of_mem_Z hz
    have e1 : (⟨g.1.1 z.1, (ne_pt_of_mem_Z hz').1⟩ : D.X.Punct) = autPunct g.1 ⟨z.1, h1.1⟩ := rfl
    have e2 : (⟨g.2.1 z.2, (ne_pt_of_mem_Z hz').2⟩ : D.Y.Punct) = autPunct g.2 ⟨z.2, h1.2⟩ := rfl
    simp only [e1, e2, heightX_autPunct, heightY_autPunct]
    congr 2
    · exact congrArg u.1.1 ((autPunct g.1).symm_apply_apply _)
    · exact congrArg (fun q => tShift (expProfile r) (u.1.2.2 q)) ((autPunct g.2).symm_apply_apply _)
  · rw [glueFun_of_notMem hz, glueFun_of_notMem fun h => hz ((map_mem_Z_iff g).1 h)]

/-- Every element of `Ẋ` is `⊕̄(1/2, u)` for an element `(1/2, u)` of `V`. -/
lemma exists_gluedPt (z : XDot D o hβ) : ∃ p ∈ vPos D o, gluedPt hβ p = z := by
  let x₀ : D.X.Dec := Classical.arbitrary _
  let y₀ : D.Y.Dec := Classical.arbitrary _
  have hγ := o.nonempty_cls.some_mem
  let q : XD D o hβ := (⟨1 / 2, by norm_num, by norm_num⟩, z)
  exact ⟨_, corH_mem hβ hγ x₀ y₀ q, congrArg Prod.snd (gluePos_corH hβ hγ x₀ y₀ q)⟩

open Classical in
/-- `c ∗ w` on `Z_a`. -/
def shiftMap (c : ℝ) (a : D.GluePar) (w : D.X.Pt × D.Y.Pt → Tgt N) (z : D.X.Pt × D.Y.Pt) : Tgt N :=
  if z ∈ Z a then tShift c (w z) else 0

include hβ in
lemma shiftMap_gluedFun (c : ℝ) {p : Ico (0 : ℝ) 1 × ZD D o} (h : p ∈ vPos D o) :
    shiftMap c (aBar p) (gluedFun β p) = gluedFun β (p.1, c +ᵥ p.2) := by
  funext z
  by_cases hz : z ∈ Z (aBar p)
  · rw [shiftMap, if_pos hz]; exact (gluedFun_vadd hβ c p.1 p.2 h hz).symm
  · rw [shiftMap, if_neg hz]
    exact (gluedFun_of_notMem (p.1, c +ᵥ p.2) (by rw [aBar_vadd]; exact hz)).symm

/-- `w ∘ g⁻¹`. -/
def pushMap (g : D.Aut) (w : D.X.Pt × D.Y.Pt → Tgt N) (z : D.X.Pt × D.Y.Pt) : Tgt N :=
  w (g.1.1.symm z.1, g.2.1.symm z.2)

lemma pushMap_gluedFun (g : D.Aut) (p : Ico (0 : ℝ) 1 × ZD D o) :
    pushMap g (gluedFun β p) = gluedFun β (p.1, g • p.2) := by
  funext z
  have h := gluedFun_smul (β := β) g p.1 p.2 (g.1.1.symm z.1, g.2.1.symm z.2)
  rw [pushMap, ← h, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

end Glued

/-! ## 4. The actions on `Ẋ` -/

section XDotAction

lemma vadd_mem_vPos {c : ℝ} {p : Ico (0 : ℝ) 1 × ZD D o} (h : p ∈ vPos D o) :
    (p.1, c +ᵥ p.2) ∈ vPos D o := ⟨(vadd_mem_vSet_iff c p.1 p.2).2 h.1, h.2⟩

lemma smul_mem_vPos {g : D.Aut} {p : Ico (0 : ℝ) 1 × ZD D o} (h : p ∈ vPos D o) :
    (p.1, g • p.2) ∈ vPos D o := ⟨(smul_mem_vSet_iff g p.1 p.2).2 h.1, h.2⟩

lemma memH3_shiftMap (c : ℝ) (z : XDot D o hβ) :
    MemH3 o.δ_pos.le (XDot.par hβ z) (shiftMap c (XDot.par hβ z) (XDot.map hβ z)) := by
  obtain ⟨p, hp, rfl⟩ := exists_gluedPt hβ z
  rw [par_gluedPt hβ hp, map_gluedPt hβ hp, shiftMap_gluedFun hβ c hp, ← aBar_vadd p.1 p.2 c]
  exact memH3_gluedFun hβ (vadd_mem_vPos hp)

lemma memH3_pushMap (g : D.Aut) (z : XDot D o hβ) :
    MemH3 o.δ_pos.le (g • XDot.par hβ z) (pushMap g (XDot.map hβ z)) := by
  obtain ⟨p, hp, rfl⟩ := exists_gluedPt hβ z
  rw [par_gluedPt hβ hp, map_gluedPt hβ hp, pushMap_gluedFun, ← aBar_smul p.1 p.2 g]
  exact memH3_gluedFun hβ (smul_mem_vPos hp)

/-- `c ∗ (a, w) = (a, c ∗ w)`. -/
def XDot.shift (c : ℝ) (z : XDot D o hβ) : XDot D o hβ :=
  XDot.mk' hβ (XDot.par hβ z) (shiftMap c (XDot.par hβ z) (XDot.map hβ z)) (XDot.abs_ne hβ z)
    (fun _ h => if_neg h) (memH3_shiftMap hβ c z)

/-- `g · (a, w) = (g · a, w ∘ g⁻¹)`. -/
def XDot.push (g : D.Aut) (z : XDot D o hβ) : XDot D o hβ :=
  XDot.mk' hβ (g • XDot.par hβ z) (pushMap g (XDot.map hβ z))
    (by rw [abs_smul_par]; exact XDot.abs_ne hβ z)
    (fun p h => XDot.map_zero hβ z _ fun h' => h (by
      have := (map_mem_Z_iff g).2 h'
      simpa using this)) (memH3_pushMap hβ g z)

/-- **`(a, w)`-part of `⊕̄(r, c ∗ u) = c ∗ ⊕̄(r, u)`.** -/
theorem gluedPt_vadd (c : ℝ) {p : Ico (0 : ℝ) 1 × ZD D o} (h : p ∈ vPos D o) :
    gluedPt hβ (p.1, c +ᵥ p.2) = XDot.shift hβ c (gluedPt hβ p) := by
  refine XDot.ext' hβ ?_ ?_
  · rw [par_gluedPt hβ (vadd_mem_vPos h), aBar_vadd]; exact (par_gluedPt hβ h).symm
  · rw [map_gluedPt hβ (vadd_mem_vPos h), ← shiftMap_gluedFun hβ c h]
    change _ = shiftMap c (XDot.par hβ (gluedPt hβ p)) (XDot.map hβ (gluedPt hβ p))
    rw [par_gluedPt hβ h, map_gluedPt hβ h]

/-- **`(a, w)`-part of `⊕̄(r, g · u) = g · ⊕̄(r, u)`.** -/
theorem gluedPt_smul (g : D.Aut) {p : Ico (0 : ℝ) 1 × ZD D o} (h : p ∈ vPos D o) :
    gluedPt hβ (p.1, g • p.2) = XDot.push hβ g (gluedPt hβ p) := by
  refine XDot.ext' hβ ?_ ?_
  · rw [par_gluedPt hβ (smul_mem_vPos h), aBar_smul]
    change _ = g • XDot.par hβ (gluedPt hβ p)
    rw [par_gluedPt hβ h]
  · rw [map_gluedPt hβ (smul_mem_vPos h), ← pushMap_gluedFun]
    change _ = pushMap g (XDot.map hβ (gluedPt hβ p))
    rw [map_gluedPt hβ h]

/-- **The action of `ℝ` on `Ẋ`.** -/
instance xdot_addAction : AddAction ℝ (XDot D o hβ) where
  vadd := XDot.shift hβ
  zero_vadd z := by
    obtain ⟨p, hp, rfl⟩ := exists_gluedPt hβ z
    change XDot.shift hβ 0 _ = _
    rw [← gluedPt_vadd hβ 0 hp, zero_vadd]
  add_vadd c c' z := by
    obtain ⟨p, hp, rfl⟩ := exists_gluedPt hβ z
    change XDot.shift hβ _ _ = XDot.shift hβ _ (XDot.shift hβ _ _)
    rw [← gluedPt_vadd hβ _ hp, ← gluedPt_vadd hβ c' hp, ← gluedPt_vadd hβ c (vadd_mem_vPos hp),
      add_vadd]

/-- **The action of the automorphisms on `Ẋ`.** -/
instance xdot_mulAction : MulAction D.Aut (XDot D o hβ) where
  smul := XDot.push hβ
  one_smul z := by
    obtain ⟨p, hp, rfl⟩ := exists_gluedPt hβ z
    change XDot.push hβ 1 _ = _
    rw [← gluedPt_smul hβ 1 hp, one_smul]
  mul_smul g g' z := by
    obtain ⟨p, hp, rfl⟩ := exists_gluedPt hβ z
    change XDot.push hβ _ _ = XDot.push hβ _ (XDot.push hβ _ _)
    rw [← gluedPt_smul hβ _ hp, ← gluedPt_smul hβ g' hp, ← gluedPt_smul hβ g (smul_mem_vPos hp),
      mul_smul]

lemma par_vadd (c : ℝ) (z : XDot D o hβ) : XDot.par hβ (c +ᵥ z) = XDot.par hβ z := rfl

/-- The values of `c ∗ (a, w)` on `Z_a`. -/
lemma map_vadd (c : ℝ) (z : XDot D o hβ) {p : D.X.Pt × D.Y.Pt} (hp : p ∈ Z (XDot.par hβ z)) :
    XDot.map hβ (c +ᵥ z) p = tShift c (XDot.map hβ z p) := if_pos hp

lemma par_smul (g : D.Aut) (z : XDot D o hβ) : XDot.par hβ (g • z) = g • XDot.par hβ z := rfl

/-- The values of `g · (a, w)`. -/
lemma map_smul_xdot (g : D.Aut) (z : XDot D o hβ) (p : D.X.Pt × D.Y.Pt) :
    XDot.map hβ (g • z) p = XDot.map hβ z (g.1.1.symm p.1, g.2.1.symm p.2) := rfl

end XDotAction

/-! ## 5. The actions on `Y` -/

section YAction

/-- **The action of `ℝ` on `Y`**, `c ∗ (0, u) = (0, c ∗ u)`, `c ∗ (r, (a, w)) = (r, (a, c ∗ w))`. -/
instance yd_addAction : AddAction ℝ (YD D o hβ) where
  vadd c := Sum.map (c +ᵥ ·) fun z => (z.1, c +ᵥ z.2)
  zero_vadd y := by
    induction y using YD.ind with
    | h0 u => exact congrArg Sum.inl (zero_vadd ℝ u)
    | h1 z => exact congrArg Sum.inr (Prod.ext rfl (zero_vadd ℝ z.2))
  add_vadd c c' y := by
    induction y using YD.ind with
    | h0 u => exact congrArg Sum.inl (add_vadd c c' u)
    | h1 z => exact congrArg Sum.inr (Prod.ext rfl (add_vadd c c' z.2))

/-- **The action of the automorphisms on `Y`**, `g · (0, u) = (0, g · u)`, `g · (r, (a, w)) = (r, (g · a, w ∘ g⁻¹))`. -/
instance yd_mulAction : MulAction D.Aut (YD D o hβ) where
  smul g := Sum.map (g • ·) fun z => (z.1, g • z.2)
  one_smul y := by
    induction y using YD.ind with
    | h0 u => exact congrArg Sum.inl (one_smul _ u)
    | h1 z => exact congrArg Sum.inr (Prod.ext rfl (one_smul _ z.2))
  mul_smul g g' y := by
    induction y using YD.ind with
    | h0 u => exact congrArg Sum.inl (mul_smul g g' u)
    | h1 z => exact congrArg Sum.inr (Prod.ext rfl (mul_smul g g' z.2))

lemma vadd_node (c : ℝ) (u : ZD D o) : c +ᵥ YD.node hβ u = YD.node hβ (c +ᵥ u) := rfl

lemma vadd_glued (c : ℝ) (z : XD D o hβ) : c +ᵥ YD.glued hβ z = YD.glued hβ (z.1, c +ᵥ z.2) := rfl

lemma smul_node (g : D.Aut) (u : ZD D o) : g • YD.node hβ u = YD.node hβ (g • u) := rfl

lemma smul_glued (g : D.Aut) (z : XD D o hβ) : g • YD.glued hβ z = YD.glued hβ (z.1, g • z.2) := rfl

/-- **`⊕̄` is `ℝ`-equivariant**: `⊕̄(r, c ∗ u) = c ∗ ⊕̄(r, u)` on `V`. -/
theorem glueBar_vadd (c : ℝ) {p : Ico (0 : ℝ) 1 × ZD D o} (h : p ∈ vSet D o) :
    glueBar hβ (p.1, c +ᵥ p.2) = c +ᵥ glueBar hβ p := by
  rcases p.1.2.1.eq_or_lt with h0 | h0
  · rw [glueBar_node hβ h0.symm, glueBar_node hβ (p := (p.1, c +ᵥ p.2)) h0.symm, vadd_node]
  · rw [glueBar_glued hβ h0, glueBar_glued hβ (p := (p.1, c +ᵥ p.2)) h0, vadd_glued]
    exact congrArg (YD.glued hβ) (Prod.ext rfl (gluedPt_vadd hβ c ⟨h, h0⟩))

/-- **`⊕̄` is `G`-equivariant**: `⊕̄(r, g · u) = g · ⊕̄(r, u)` on `V`. -/
theorem glueBar_smul (g : D.Aut) {p : Ico (0 : ℝ) 1 × ZD D o} (h : p ∈ vSet D o) :
    glueBar hβ (p.1, g • p.2) = g • glueBar hβ p := by
  rcases p.1.2.1.eq_or_lt with h0 | h0
  · rw [glueBar_node hβ h0.symm, glueBar_node hβ (p := (p.1, g • p.2)) h0.symm, smul_node]
  · rw [glueBar_glued hβ h0, glueBar_glued hβ (p := (p.1, g • p.2)) h0, smul_glued]
    exact congrArg (YD.glued hβ) (Prod.ext rfl (gluedPt_smul hβ g ⟨h, h0⟩))

/-- The two actions on `Y` commute. -/
theorem smul_vadd_yd (g : D.Aut) (c : ℝ) (y : YD D o hβ) : g • (c +ᵥ y) = c +ᵥ (g • y) := by
  obtain ⟨p, rfl⟩ := glueBar_surjective hβ y
  change g • (c +ᵥ glueBar hβ p.1) = c +ᵥ (g • glueBar hβ p.1)
  rw [← glueBar_vadd hβ c p.2, ← glueBar_smul hβ g p.2,
    ← glueBar_smul hβ g (p := (p.1.1, c +ᵥ p.1.2)) ((vadd_mem_vSet_iff c _ _).2 p.2),
    ← glueBar_vadd hβ c (p := (p.1.1, g • p.1.2)) ((smul_mem_vSet_iff g _ _).2 p.2)]
  rfl

end YAction

end SFT
