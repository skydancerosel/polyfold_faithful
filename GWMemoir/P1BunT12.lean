import GWMemoir.P1BunT7
import GWMemoir.P1Ori14

/-!
# The bundle transitions of `p1bw13Nodal` as an explicit cocycle, and its complex linearity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (Proposition 3.39,
p. 98) and Section 4 (Theorem 1.11 = Theorem 4.6, p. 101, Theorem 1.12, p. 9), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])` on the family `P1GData2`.

`GWMemoir.P1BunT2`–`P1BunT7` give the existence statement `P1GBTrans` from fibre charts
`Φ_i(x) : L_i(x) → Y` over the overlaps with `Ψ_sm` and coordinates `T_i(x) : L_i(x) → X` at the
objects isomorphic to no object of `Ψ_sm`.  `memoir_theorem_1_12_p1_main4` asks for the cocycle
as data (`P1ordTrans`, `GWMemoir.P1Ori13`).  Here it is named:

  `T_{ij}(x, y) = r_j(y) ∘ e_i(x)`, with `e = (Φ, 0)` or `(0, T)`, `r = Φ⁻¹` or `T⁻¹`.

## Main results

* `p1bu1_hre`, `p1bu1_hproj`, `p1bu1_hsec`: the coordinates `p1btEc`, `p1btRc` are coordinates
  of the fibres;
* **`p1bu1T`**: the cocycle; `p1bu1T_sm` (`T_{ij}(x, y) = Φ⁻¹_j(y) Φ_i(x)` over the overlaps with
  `Ψ_sm`), `p1bu1T_zero` (`T_{ij}(x, y) = T⁻¹_j(y) T_i(x)` at the other points);
* **`p1bu1_ordTrans`**: `P1ordTrans` for `p1bu1T` from `P1BtFib`, `P1BtZero`, `P1BtOffFib`;
  **`p1bu1_ordTrans_w13`**: on the data `p1bw13Nodal` of the covering family, from `P1Bt5Data`,
  `P1BtZero` and `P1Bt7Off`, the inputs of `p1bt7_trans_w13`;
* `P1Bu1CxFor J T`: `T` is complex linear for *given* complex structures `J_i(x)`;
  **`p1bu1_cxFor`**: `p1bu1T` is complex linear for the complex structures carried from `Y`, `X`;
  `p1bu1_cxFor_natural`: for given `J_i(x)` which `Φ_i(x)`, `T_i(x)` intertwine with those of
  `Y`, `X`;
* **`p1bu1_cx_iff`**: for every cocycle `T`, `P1TransCx T` holds exactly when every fibre
  `L_i(x)` has some complex structure; **`p1bu1_cx_iff_zero`**: it is enough to have one at the
  points isomorphic to no object of `Ψ_sm`.  So `P1TransCx` alone is a statement on the fibres;
  the statement on the transitions is `P1Bu1CxFor` for the complex structures of the forms.
* `p1bu1_nil_witness`: the hypotheses together on the family with the smooth chart alone.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The cocycle of the coordinates `p1btEc`, `p1btRc` -/

section Coc

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {In : P1G2TransIn D}
  {h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)}
  {F : P1GIdx nN nT nC → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {B : ∀ i, GwIsoBunData (p1gbΨ D In h322 i).toUniformizer (F i)}
  {g : ∀ i x, (B i).rep.L x}
  {Y : Type 1} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {X : Type 1} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Φ : ∀ i (x : (p1gbΨ D In h322 i).O), (B i).rep.L x →L[ℝ] Y}
  {Φi : ∀ i (x : (p1gbΨ D In h322 i).O), Y →L[ℝ] (B i).rep.L x}
  {T : ∀ i (x : (p1gbΨ D In h322 i).O), (B i).rep.L x →L[ℝ] X}
  {Ti : ∀ i (x : (p1gbΨ D In h322 i).O), X →L[ℝ] (B i).rep.L x}

local notation "ΨB" => p1gbΨ D In h322
local notation "ZB" => p1btZ D In h322

/-- `r_i(x)` is a left inverse of `e_i(x)`. -/
theorem p1bu1_hre (HF : P1BtFib D In h322 B g Φ Φi) (HZ : P1BtZero D In h322 B g T Ti) :
    ∀ i x v, p1btRc Φi Ti i x (p1btEc Φ T i x v) = v := by
  intro i x v
  by_cases hx : ZB i x
  · rw [p1btEc_of hx, p1btRc_of hx]
    exact HZ.inv i x hx v
  · rw [p1btEc_not hx, p1btRc_not hx]
    exact HF.inv₁ i x hx v

/-- `e_j(y) r_j(y)` is the identity on the image of `e_i(x)` at isomorphic objects. -/
theorem p1bu1_hproj (HF : P1BtFib D In h322 B g Φ Φi) (HZ : P1BtZero D In h322 B g T Ti) :
    ∀ i x j y, MBRel (ΨB) i x j y → ∀ v,
      p1btEc Φ T j y (p1btRc Φi Ti j y (p1btEc Φ T i x v)) = p1btEc Φ T i x v := by
  intro i x j y hxy v
  by_cases hx : ZB i x
  · have hy := (p1btZ_iff hxy).1 hx
    rw [p1btEc_of hx, p1btRc_of hy, p1btEc_of hy, HZ.proj i x j y hxy hx v]
  · have hy : ¬ ZB j y := fun h => hx ((p1btZ_iff hxy).2 h)
    rw [p1btEc_not hx, p1btRc_not hy, p1btEc_not hy, HF.inv₂ j y hy]

/-- The coordinates of the sections agree at isomorphic objects. -/
theorem p1bu1_hsec (HF : P1BtFib D In h322 B g Φ Φi) (HZ : P1BtZero D In h322 B g T Ti) :
    ∀ i x j y, MBRel (ΨB) i x j y → p1btEc Φ T i x (g i x) = p1btEc Φ T j y (g j y) := by
  intro i x j y hxy
  by_cases hx : ZB i x
  · have hy := (p1btZ_iff hxy).1 hx
    rw [p1btEc_of hx, p1btEc_of hy, HZ.sec i x j y hxy hx]
  · have hy : ¬ ZB j y := fun h => hx ((p1btZ_iff hxy).2 h)
    obtain ⟨z, hz⟩ := p1bt_exists_sm hx
    rw [p1btEc_not hx, p1btEc_not hy, HF.sec i x z hz, HF.sec j y z (hxy.symm.trans hz)]

/-- **The cocycle of the bundle transitions**: `T_{ij}(x, y) = r_j(y) ∘ e_i(x)`. -/
def p1bu1T (HF : P1BtFib D In h322 B g Φ Φi) (HZ : P1BtZero D In h322 B g T Ti) :
    MBCocycle (ΨB) B :=
  mbCocycleOfCoords (p1btEc Φ T) (p1btRc Φi Ti) (p1bu1_hre HF HZ) (p1bu1_hproj HF HZ)

/-- Over the overlaps with `Ψ_sm`: `T_{ij}(x, y) = Φ⁻¹_j(y) ∘ Φ_i(x)`. -/
theorem p1bu1T_sm (HF : P1BtFib D In h322 B g Φ Φi) (HZ : P1BtZero D In h322 B g T Ti)
    {i j : P1GIdx nN nT nC} {x : (ΨB i).O} {y : (ΨB j).O} (h : MBRel (ΨB) i x j y)
    (hx : ¬ ZB i x) (v : (B i).rep.L x) : (p1bu1T HF HZ).T i j x y v = Φi j y (Φ i x v) := by
  have hy : ¬ ZB j y := fun h' => hx ((p1btZ_iff h).2 h')
  change p1btRc Φi Ti j y (p1btEc Φ T i x v) = _
  rw [p1btEc_not hx, p1btRc_not hy]

/-- At the points isomorphic to no object of `Ψ_sm`: `T_{ij}(x, y) = T⁻¹_j(y) ∘ T_i(x)`. -/
theorem p1bu1T_zero (HF : P1BtFib D In h322 B g Φ Φi) (HZ : P1BtZero D In h322 B g T Ti)
    {i j : P1GIdx nN nT nC} {x : (ΨB i).O} {y : (ΨB j).O} (h : MBRel (ΨB) i x j y)
    (hx : ZB i x) (v : (B i).rep.L x) : (p1bu1T HF HZ).T i j x y v = Ti j y (T i x v) := by
  have hy : ZB j y := (p1btZ_iff h).1 hx
  change p1btRc Φi Ti j y (p1btEc Φ T i x v) = _
  rw [p1btEc_of hx, p1btRc_of hy]

/-- **`P1ordTrans` for the explicit cocycle `p1bu1T`** from the fibre charts, the coordinates at
the objects off `Ψ_sm` and the fibre parts off the overlap. -/
theorem p1bu1_ordTrans [∀ i, CompleteSpace (F i)] (HF : P1BtFib D In h322 B g Φ Φi)
    (HZ : P1BtZero D In h322 B g T Ti) (HO : P1BtOffFib D In h322 B Φ Φi T Ti) :
    P1ordTrans D In h322 B g (p1bu1T HF HZ) := by
  have hcd := p1bt_coordData (p1bu1_hre HF HZ) (p1bu1_hproj HF HZ) (p1bt_hN HF) (p1bt_off HO)
  exact ⟨mb_trans_of_local fun i j a => mbLocalData_of_coord (p1bu1_hre HF HZ)
      (p1bu1_hproj HF HZ) _ (p1gb_memS D In h322) (p1gb_hG D In h322) a
      (hcd i j _ _ (mbRel_of_tr _ (p1gb_memS D In h322) a)),
    fun i j x y h => mbCocycleOfCoords_sec _ _ (p1bu1_hre HF HZ) (p1bu1_hproj HF HZ)
      _ (p1bu1_hsec HF HZ i x j y h)⟩

end Coc

/-! ## 2. Complex linearity -/

section Cx

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {In : P1G2TransIn D}
  {h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)}
  {F : P1GIdx nN nT nC → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {B : ∀ i, GwIsoBunData (p1gbΨ D In h322 i).toUniformizer (F i)}
  {g : ∀ i x, (B i).rep.L x}

local notation "ΨB" => p1gbΨ D In h322
local notation "ZB" => p1btZ D In h322

/-- **The transitions `T` are complex linear for the given complex structures `J_i(x)`** on the
fibres `L_i(x)`: `J_i(x)² = -1` and `T_{ij}(x, y) J_i(x) = J_j(y) T_{ij}(x, y)` at isomorphic
objects.  `P1TransCx T` is `∃ J, P1Bu1CxFor J T`. -/
def P1Bu1CxFor (J : ∀ i (x : (ΨB i).O), (B i).rep.L x →L[ℝ] (B i).rep.L x)
    (T : MBCocycle (ΨB) B) : Prop :=
  (∀ i x v, J i x (J i x v) = -v) ∧
    ∀ i j x y, MBRel (ΨB) i x j y → ∀ v, T.T i j x y (J i x v) = J j y (T.T i j x y v)

theorem p1bu1_cx_of_for {J : ∀ i (x : (ΨB i).O), (B i).rep.L x →L[ℝ] (B i).rep.L x}
    {T : MBCocycle (ΨB) B} (h : P1Bu1CxFor J T) : P1TransCx D In h322 T := ⟨J, h⟩

open scoped Classical in
/-- **`P1TransCx` is a statement on the fibres**: for every cocycle `T`, the transitions are
complex linear for some complex structures exactly when every fibre `L_i(x)` has one: choose a
point in each isomorphism class and carry its complex structure along `T`. -/
theorem p1bu1_cx_iff (T : MBCocycle (ΨB) B) :
    P1TransCx D In h322 T ↔ ∀ i (x : (ΨB i).O), ∃ J : (B i).rep.L x →L[ℝ] (B i).rep.L x,
      ∀ v, J (J v) = -v := by
  constructor
  · rintro ⟨J, hJ, -⟩ i x
    exact ⟨J i x, hJ i x⟩
  intro H
  let P := Σ i, (ΨB i).O
  let c : P → P := fun p => @Classical.epsilon P ⟨p⟩ fun q : P => MBRel (ΨB) p.1 p.2 q.1 q.2
  have hc : ∀ p, MBRel (ΨB) p.1 p.2 (c p).1 (c p).2 := fun p =>
    @Classical.epsilon_spec P (fun q : P => MBRel (ΨB) p.1 p.2 q.1 q.2) ⟨p, rfl⟩
  have hcc : ∀ p q : P, MBRel (ΨB) p.1 p.2 q.1 q.2 → c p = c q := by
    intro p q h
    have : (fun r : P => MBRel (ΨB) p.1 p.2 r.1 r.2) = fun r => MBRel (ΨB) q.1 q.2 r.1 r.2 :=
      funext fun r => propext ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
    change @Classical.epsilon P ⟨p⟩ _ = @Classical.epsilon P ⟨q⟩ _
    rw [this]
  choose J₀ hJ₀ using H
  have key : ∀ (i j : P1GIdx nN nT nC) (x : (ΨB i).O) (y : (ΨB j).O) (r : P),
      MBRel (ΨB) i x j y → MBRel (ΨB) j y r.1 r.2 → ∀ v,
      T.T i j x y (T.T r.1 i r.2 x (J₀ r.1 r.2 (T.T i r.1 x r.2 v))) =
        T.T r.1 j r.2 y (J₀ r.1 r.2 (T.T j r.1 y r.2 (T.T i j x y v))) := by
    intro i j x y r h h' v
    rw [T.T_comp r.1 i j r.2 x y (h.trans h').symm h, T.T_comp i j r.1 x y r.2 h h']
  refine ⟨fun i x => (T.T (c ⟨i, x⟩).1 i (c ⟨i, x⟩).2 x).comp
    ((J₀ (c ⟨i, x⟩).1 (c ⟨i, x⟩).2).comp (T.T i (c ⟨i, x⟩).1 x (c ⟨i, x⟩).2)), ?_, ?_⟩
  · intro i x v
    have h := hc ⟨i, x⟩
    simp only [ContinuousLinearMap.comp_apply]
    rw [T.T_comp _ i _ _ x _ h.symm h, T.T_self, hJ₀, map_neg, T.T_comp i _ i x _ x h h.symm,
      T.T_self]
  · intro i j x y hxy v
    have e : c ⟨i, x⟩ = c ⟨j, y⟩ := hcc ⟨i, x⟩ ⟨j, y⟩ hxy
    simp only [ContinuousLinearMap.comp_apply]
    rw [e]
    exact key i j x y (c ⟨j, y⟩) hxy (hc ⟨j, y⟩) v

/-- **It is enough to have complex structures at the points isomorphic to no object of `Ψ_sm`**
and on the fibres of `Ψ_sm`. -/
theorem p1bu1_cx_iff_zero (T : MBCocycle (ΨB) B)
    (hsm : ∀ z : (ΨB .sm).O, ∃ J : (B .sm).rep.L z →L[ℝ] (B .sm).rep.L z, ∀ v, J (J v) = -v) :
    P1TransCx D In h322 T ↔ ∀ i (x : (ΨB i).O), ZB i x →
      ∃ J : (B i).rep.L x →L[ℝ] (B i).rep.L x, ∀ v, J (J v) = -v := by
  rw [p1bu1_cx_iff]
  refine ⟨fun h i x _ => h i x, fun h i x => ?_⟩
  by_cases hx : ZB i x
  · exact h i x hx
  · obtain ⟨z, hz⟩ := p1bt_exists_sm hx
    obtain ⟨J, hJ⟩ := hsm z
    refine ⟨(T.T .sm i z x).comp (J.comp (T.T i .sm x z)), fun v => ?_⟩
    simp only [ContinuousLinearMap.comp_apply]
    rw [T.T_comp .sm i .sm z x z hz.symm hz, T.T_self, hJ, map_neg,
      T.T_comp i .sm i x z x hz hz.symm, T.T_self]

variable {Y : Type 1} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {X : Type 1} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Φ : ∀ i (x : (p1gbΨ D In h322 i).O), (B i).rep.L x →L[ℝ] Y}
  {Φi : ∀ i (x : (p1gbΨ D In h322 i).O), Y →L[ℝ] (B i).rep.L x}
  {T : ∀ i (x : (p1gbΨ D In h322 i).O), (B i).rep.L x →L[ℝ] X}
  {Ti : ∀ i (x : (p1gbΨ D In h322 i).O), X →L[ℝ] (B i).rep.L x}

/-- **Complex linearity for given complex structures of the fibres**: if `Φ_i(x)` (over the
overlaps with `Ψ_sm`) and `T_i(x)` (at the other points) intertwine `J_i(x)` with the complex
structures `J_Y` of `Y` and `J_X` of `X`, the cocycle `p1bu1T` is complex linear for `J`. -/
theorem p1bu1_cxFor_natural (HF : P1BtFib D In h322 B g Φ Φi) (HZ : P1BtZero D In h322 B g T Ti)
    (J : ∀ i (x : (ΨB i).O), (B i).rep.L x →L[ℝ] (B i).rep.L x)
    (hJ : ∀ i x v, J i x (J i x v) = -v) (JY : Y →L[ℝ] Y) (JX : X →L[ℝ] X)
    (hΦ : ∀ i x, ¬ ZB i x → ∀ v, Φ i x (J i x v) = JY (Φ i x v))
    (hT : ∀ i x, ZB i x → ∀ v, T i x (J i x v) = JX (T i x v)) :
    P1Bu1CxFor J (p1bu1T HF HZ) := by
  refine ⟨hJ, fun i j x y hxy v => ?_⟩
  by_cases hx : ZB i x
  · have hy := (p1btZ_iff hxy).1 hx
    rw [p1bu1T_zero HF HZ hxy hx, p1bu1T_zero HF HZ hxy hx, hT i x hx]
    have h1 := hT j y hy (Ti j y (T i x v))
    rw [HZ.proj i x j y hxy hx v] at h1
    rw [← h1, HZ.inv j y hy]
  · have hy : ¬ ZB j y := fun h => hx ((p1btZ_iff hxy).2 h)
    rw [p1bu1T_sm HF HZ hxy hx, p1bu1T_sm HF HZ hxy hx, hΦ i x hx]
    have h1 := hΦ j y hy (Φi j y (Φ i x v))
    rw [HF.inv₂ j y hy] at h1
    rw [← h1, HF.inv₁ j y hy]

/-- **Complex linearity for the complex structures carried from `Y`, `X`**: `J_i(x) = r_i(x) ∘
(J_Y × J_X) ∘ e_i(x)`, when `J_X` preserves the images of the `T_i(x)`. -/
theorem p1bu1_cxFor (HF : P1BtFib D In h322 B g Φ Φi) (HZ : P1BtZero D In h322 B g T Ti)
    (JY : Y →L[ℝ] Y) (hJY : ∀ w, JY (JY w) = -w) (JX : X →L[ℝ] X) (hJX : ∀ w, JX (JX w) = -w)
    (hinv : ∀ i x, ZB i x → ∀ v, T i x (Ti i x (JX (T i x v))) = JX (T i x v)) :
    P1Bu1CxFor (fun i x => (p1btRc Φi Ti i x).comp ((JY.prodMap JX).comp (p1btEc Φ T i x)))
      (p1bu1T HF HZ) := by
  have e0 : ∀ i x, ZB i x → ∀ v, p1btRc Φi Ti i x ((JY.prodMap JX) (p1btEc Φ T i x v)) =
      Ti i x (JX (T i x v)) := fun i x hx v => by rw [p1btRc_of hx, p1btEc_of hx]; rfl
  have e1 : ∀ i x, ¬ ZB i x → ∀ v, p1btRc Φi Ti i x ((JY.prodMap JX) (p1btEc Φ T i x v)) =
      Φi i x (JY (Φ i x v)) := fun i x hx v => by rw [p1btRc_not hx, p1btEc_not hx]; rfl
  refine p1bu1_cxFor_natural HF HZ _ (fun i x v => ?_) JY JX (fun i x hx v => ?_)
    fun i x hx v => ?_
  · by_cases hx : ZB i x
    · change p1btRc Φi Ti i x ((JY.prodMap JX) (p1btEc Φ T i x
        (p1btRc Φi Ti i x ((JY.prodMap JX) (p1btEc Φ T i x v))))) = -v
      rw [e0 i x hx, e0 i x hx, hinv i x hx, hJX, map_neg, HZ.inv i x hx]
    · change p1btRc Φi Ti i x ((JY.prodMap JX) (p1btEc Φ T i x
        (p1btRc Φi Ti i x ((JY.prodMap JX) (p1btEc Φ T i x v))))) = -v
      rw [e1 i x hx, e1 i x hx, HF.inv₂ i x hx, hJY, map_neg, HF.inv₁ i x hx]
  · exact (congrArg _ (e1 i x hx v)).trans (HF.inv₂ i x hx _)
  · exact (congrArg _ (e0 i x hx v)).trans (hinv i x hx v)

end Cx

/-! ## 3. On the covering family of `p1bw13Nodal` -/

section W13

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)
  {X : Type 1} [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option hygiene false in
local notation "NW" => p1bw13Nodal CF In h322 hrN hrT hrC
set_option hygiene false in
local notation "CW" => p1bt5Charts (TF := TF) (CF := CF) (hzN := p1bz6_zeros In h322 hrN)
  (hzT := p1bwT_zeros In h322 hrT) (hzC := p1bw13_zeros CF In h322 hrC) H

/-- **The cocycle of the bundle transitions on the covering family**, from the ambient fibre maps
`P1Bt5Data` and the coordinates `P1BtZero`. -/
def p1bu1T_w13 (H : P1Bt5Data NF In h322)
    {T : ∀ i (x : (p1gbΨ D In h322 i).O), (p1gbAllB NW i).rep.L x →L[ℝ] X}
    {Ti : ∀ i (x : (p1gbΨ D In h322 i).O), X →L[ℝ] (p1gbAllB NW i).rep.L x}
    (HZ : P1BtZero D In h322 (p1gbAllB NW) (p1gbAllG NW) T Ti) :
    MBCocycle (p1gbΨ D In h322) (p1gbAllB NW) :=
  p1bu1T (p1bt3_fib (CW)) HZ

/-- **`P1ordTrans` for the explicit cocycle `p1bu1T_w13` on the covering family**, from the
inputs `P1Bt5Data`, `P1BtZero`, `P1Bt7Off` of `p1bt7_trans_w13`. -/
theorem p1bu1_ordTrans_w13 (H : P1Bt5Data NF In h322)
    {T : ∀ i (x : (p1gbΨ D In h322 i).O), (p1gbAllB NW i).rep.L x →L[ℝ] X}
    {Ti : ∀ i (x : (p1gbΨ D In h322 i).O), X →L[ℝ] (p1gbAllB NW i).rep.L x}
    (HZ : P1BtZero D In h322 (p1gbAllB NW) (p1gbAllG NW) T Ti)
    (HO : P1Bt7Off (hzN := p1bz6_zeros In h322 hrN) (hzT := p1bwT_zeros In h322 hrT)
      (hzC := p1bw13_zeros CF In h322 hrC) (p1bt3Φ (CW)) (p1bt3Φi (CW)) T Ti) :
    P1ordTrans D In h322 (p1gbAllB NW) (p1gbAllG NW) (p1bu1T_w13 CF In h322 hrN hrT hrC H HZ) :=
  p1bu1_ordTrans (p1bt3_fib (CW)) HZ (p1bt7_offFib HO)

end W13

/-! ## 4. The hypotheses are met together -/

section Nil

variable (D : P1GData2 0 0 0) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

local notation "N0" => p1gbNodal_nil D In h322

/-- **The hypotheses of `p1bu1_ordTrans` and `p1bu1_cx_iff_zero` are met together** on the family
with the smooth chart alone. -/
theorem p1bu1_nil_witness :
    P1ordTrans D In h322 (p1gbAllB (N0)) (p1gbAllG (N0))
        (p1bu1T (p1bt_fib_nil D In h322) (p1bt_zero_nil D In h322 (X := p1gbFsm D) 0 0)) ∧
      P1TransCx D In h322
        (p1bu1T (p1bt_fib_nil D In h322) (p1bt_zero_nil D In h322 (X := p1gbFsm D) 0 0)) := by
  refine ⟨p1bu1_ordTrans _ _ (p1bt_offFib_nil D In h322 0 0),
    (p1bu1_cx_iff_zero _ fun z => ⟨p1ordJnil D In h322 .sm z, p1ordJL_sq D In h322 z⟩).2 ?_⟩
  rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x hx
  · exact absurd hx (p1btZ_sm x)
  all_goals exact j.elim0

end Nil

end GWMemoir
