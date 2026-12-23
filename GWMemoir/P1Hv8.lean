import GWMemoir.P1Hv7
import GWMemoir.P1Hu8
import GWMemoir.P1Hk11

/-!
# The twisted charts on the chain at glued points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued points),
for genus `0`, three marked points and `Q = S²`.

* `P1hvRad C r`: the bound of the radius: the maps of the main sphere without twist have an
  injective derivative at the two slice points; it does not depend on the twist, `P1hvRad.mono`,
  `p1hv8_exists_rad`;
* **`p1hv8_mc`**: the twisted chart at a point with `a₁, a₂ ≠ 0`, read in the maps (`P1huMC`);
* **`p1hv8_chartAt`**: at every such point the twisted chart has a local chart into the model at a
  smooth centre;
* **`p1hv8_locAt_of_chart`**: at such a point the twisted chart is locally comparable with every
  chart of any category which has a local chart into a smooth model at the other point;
* **`p1hv8_Csm`**: a twisted chart on the chain and a smooth chart are locally comparable at all
  pairs of points with isomorphic objects.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The bound of the radius -/

/-- **The bound of the radius for the comparison at glued points**, a condition on the space of
sections at the centre without twist. -/
structure P1hvRad (C : NTChart chain3 ntCentre3) (r : ℝ) : Prop where
  rad0 : P1g52Rad C (pt 0) r
  rad1 : P1g52Rad C (pt 1) r

lemma P1hvRad.mono {C : NTChart chain3 ntCentre3} {r r' : ℝ} (h : P1hvRad C r) (hr : r' ≤ r) :
    P1hvRad C r' := ⟨h.rad0.mono hr, h.rad1.mono hr⟩

/-- **The bound holds for all small radii.** -/
theorem p1hv8_exists_rad {C : NTChart chain3 ntCentre3} (hL : C.L = p1NLoc)
    (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) : ∃ r > 0, P1hvRad C r := by
  obtain ⟨e, he⟩ := hσ
  obtain ⟨r, hr, h0, h1⟩ := p1g52_exists_rad01 C hL he
  exact ⟨r, hr, h0, h1⟩

section Chart

variable {C : NTChart chain3 ntCentre3} (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
  (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) {D : P1hhDat} (h : P1hhOK C D)
  (hr : P1hvRad C D.r)

local notation "β₀" => isCutoff_stdCutoff
local notation "ET" => parDom (ℂ × ℂ) (ntEuSc C)

/-! ## 2. The twisted chart, read in the maps -/

include h1 hL hσ h hr in
/-- **The twisted chart at a point with `a₁, a₂ ≠ 0`, read in the maps.** -/
theorem p1hv8_mc {x₀ : ET 0} (hx₀ : x₀ ∈ p1hhO C β₀ D) (h₁ : x₀.1.1 ≠ 0) (h₂ : x₀.1.2 ≠ 0)
    (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) :
    ∃ (C' : P1ggCentre) (v₀ : C'.W 0), P1huMC (p1hhO C β₀ D) (p1hv7Tx C D) C' x₀ v₀ := by
  obtain ⟨ρ, hA, hρ1, hthin⟩ := p1hv7_rho h
  set τ := D.lab with hτ
  set p₀ : ℂ × ℂ := x₀.1 with hp₀
  have ha : p₀ ∈ p1cvΛ := p1hv6_mem hx₀ h₁ h₂
  have hpL : p₀ ∈ p1hv7L D.s :=
    ⟨⟨ha.1, p1hh_lt₁ ⟨x₀, hx₀⟩⟩, ⟨ha.2, p1hh_lt₂ ⟨x₀, hx₀⟩⟩⟩
  have hR := p1hv7_tw hA hρ1.le hthin τ
  have hRi := p1hv7_twInv hA hρ1.le hthin τ
  -- the centres
  have hTc : Continuous (p1g49Tx C τ p1Std x₀) := p1g49_continuous_Tx C τ p1Std ha
  have hTc' : Continuous (p1hv7Tx C D x₀) := by
    have h2 : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘ fun y : S2 =>
        (p1hv7B D.A D.lab p₀ y, p1g49Tx C τ p1Std x₀ y)) :=
      contMDiff_p1Mob.continuous.comp ((p1hu5_B_smooth hR hpL).continuous.prodMk hTc)
    exact h2
  obtain ⟨u, hu, hh⟩ := p1g6_exists_smooth_hemi hTc
  obtain ⟨u', hu', hh'⟩ := p1g6_exists_smooth_hemi hTc'
  obtain ⟨As, hAs, hDu, hDu', hat, hat'⟩ := p1hk7_exists_atlas hu.continuous hu'.continuous
  set C₁ := p1g14C hu As hDu δs h0s hmonos with hC₁
  set C₂ := p1g14C hu' As hDu' δs h0s hmonos with hC₂
  obtain ⟨v₀, M⟩ := p1hv6_mc0 h1 hL hσ hr.rad0 hr.rad1 hx₀ h₁ h₂ τ p1Std hu hAs hDu hat δs h0s
    hmonos hh
  obtain ⟨enc, dec, hed⟩ := p1hu8_enc (ℂ × ℂ) p1hu8_finrank
  have hE₀ : p1hk8E C₁ v₀ = p1g49Tx C τ p1Std x₀ := by
    obtain ⟨U, F, -, hz, -, hF, hU⟩ := M.fwd
    rw [← hF]; exact hU _ hz
  have hℓ : IsScSmooth (E := ET) (F := ScBanach.const (ℂ × ℂ)) univ fun z => z.1 :=
    ((ScBanach.const (ℂ × ℂ)).prodFstOp (ntEuSc C)).isScSmooth (isScDomain_univ _)
  -- the parameters on the model without twist
  have hval := p1hv7_val0 hL hσ hx₀ h₁ h₂
  have hinj₀ : ∀ l : Fin 2, Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hk8E C₁ v₀)
      (p1csThi τ p₀.1 p₀.2 (pt (Fin.castSucc l)))) := fun l => by
    rw [hE₀]
    refine (p1g53_Tx_mfderiv_inj C τ p1Std hL ha l (r := D.r) ?_ (p1hh_norm_lt ⟨x₀, hx₀⟩)).2
    fin_cases l
    · exact hr.rad0
    · exact hr.rad1
  obtain ⟨-, γ, -, -, -, -, -, hγ⟩ := p1hv7_param (p1hk8_at hu hDu δs h0s hmonos hat) τ ha
    (v₀ := v₀) (t₀ := pt 0) (t₁ := pt 1) ((congrFun hE₀ _).trans (hval 0))
    ((congrFun hE₀ _).trans (hval 1)) (hinj₀ 0) (hinj₀ 1)
  refine ⟨C₂, p1hu7_twist hu hu' hDu hDu' δs h0s hmonos M hed hR hRi (p1hv7_B_Bi D.A D.lab)
    (p1hv7_Bi_B D.A D.lab) hℓ hpL (fun z y => rfl) hh' fun v₀' hv₀' => ?_⟩
  -- the parameters on the model with twist
  have hinj' : ∀ l : Fin 2, Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hk8E C₂ v₀')
      (p1csThi τ p₀.1 p₀.2 (pt (Fin.castSucc l)))) := fun l => by
    rw [hv₀']; exact p1hv7_inj hL h hσ hx₀ h₁ h₂ h1 l
  have hval' := p1hv7_val hL h hσ hx₀ h₁ h₂
  obtain ⟨O, α, hOo, hvO, hα₀, hαs, hαv, -⟩ := p1hv7_param (p1hk8_at hu' hDu' δs h0s hmonos hat')
    τ ha (v₀ := v₀') (t₀ := p1Mob (p1hhCmp D.A 0 (pt 0)) (pt 0))
    (t₁ := p1Mob (p1hhCmp D.A 0 (pt 1)) (pt 1)) ((congrFun hv₀' _).trans (hval' 0))
    ((congrFun hv₀' _).trans (hval' 1)) (hinj' 0) (hinj' 1)
  have hαc : ContinuousAt α v₀' := (hαs 0).continuousOn_base.continuousAt (hOo.mem_nhds hvO)
  -- the parameters stay in the set where the twist near the slice points is known
  have hfar : ∀ p ∈ p1hv7L D.s, ∀ l : Fin 2,
      p1hv7B D.A D.lab p (p1csThi τ p.1 p.2 (pt (Fin.castSucc l))) =
        p1hhCmp D.A 0 (pt (Fin.castSucc l)) := fun p hp l => by
    have k := p1hv7_B_far hA D.lab (p := p) hp.1.1 (hthin _ hp.1.1.1 hp.1.2)
      (hthin _ hp.2.1.1 hp.2.2) (y := p1csThi τ p.1 p.2 (pt (Fin.castSucc l)))
      (Or.inr (hρ1.trans (p1hv7_far τ hp.1.1 p.2 l)))
      (Or.inr (by rw [p1csThm_p1csThi, p1hv7_chi]; exact hρ1))
    rwa [p1csThm_p1csThi] at k
  set O' : Set (C₂.W 0) := O ∩ α ⁻¹' p1hv7L D.s with hO'
  have hO'o : IsOpen O' :=
    (hαs 0).continuousOn_base.isOpen_inter_preimage hOo (p1hv7_isOpen_L D.s)
  have hvO' : v₀' ∈ O' := ⟨hvO, by rw [mem_preimage, hα₀]; exact hpL⟩
  refine ⟨O', α, hO'o, hvO', hα₀, hαs.of_subset (p1nsi_isScDomain hO'o) inter_subset_left, ?_⟩
  have c1 : ContinuousAt (fun q : C₂.W 0 × (C₁.W 0 × (ℂ × ℂ)) => q.1) (v₀', (v₀, p₀)) :=
    continuousAt_fst
  have c2 : ContinuousAt (fun q : C₂.W 0 × (C₁.W 0 × (ℂ × ℂ)) => q.2) (v₀', (v₀, p₀)) :=
    continuousAt_snd
  have c3 : ContinuousAt (fun q : C₂.W 0 × (C₁.W 0 × (ℂ × ℂ)) => ((q.2.1, α q.1) :
      C₁.W 0 × (ℂ × ℂ))) (v₀', (v₀, p₀)) :=
    (continuous_fst.continuousAt.comp c2).prodMk (ContinuousAt.comp (g := α)
      (f := fun q : C₂.W 0 × (C₁.W 0 × (ℂ × ℂ)) => q.1) hαc c1)
  have hγ2 : ∀ᶠ p : C₁.W 0 × (ℂ × ℂ) in 𝓝 (v₀, (α v₀' : ℂ × ℂ)),
      p1hk8E C₁ p.1 (p1csThi τ p.2.1 p.2.2 (pt 0)) = pt 0 →
        p1hk8E C₁ p.1 (p1csThi τ p.2.1 p.2.2 (pt 1)) = pt 1 → γ p.1 = p.2 := by
    rw [hα₀]; exact hγ
  filter_upwards [c1.eventually (hO'o.mem_nhds hvO'), c2.eventually hγ,
    Filter.Tendsto.eventually c3 hγ2,
    (continuous_snd.continuousAt.comp c2).eventually (isOpen_p1cvΛ.mem_nhds ha)]
    with q q1 q2 q3 q4 z hz hℓz hTz hw
  have hzL : z.1 ∈ p1cvΛ := by
    have e : (z.1 : ℂ × ℂ) = q.2.2 := hℓz
    rw [e]; exact q4
  have k1 : ∀ l : Fin 2, p1hk8E C₁ q.2.1 (p1csThi τ q.2.2.1 q.2.2.2 (pt (Fin.castSucc l))) =
      pt (Fin.castSucc l) := fun l => by
    have e : (z.1 : ℂ × ℂ) = q.2.2 := hℓz
    rw [← hTz, ← e]
    exact p1hv7_val0 hL hσ hz hzL.1.1 hzL.2.1 l
  obtain ⟨m1, m2, m3⟩ := hαv q.1 q1.1
  have k2 : ∀ l : Fin 2, p1hk8E C₁ q.2.1 (p1csThi τ (α q.1).1 (α q.1).2 (pt (Fin.castSucc l))) =
      pt (Fin.castSucc l) := fun l => by
    have m : p1hk8E C₂ q.1 (p1csThi τ (α q.1).1 (α q.1).2 (pt (Fin.castSucc l))) =
        p1Mob (p1hhCmp D.A 0 (pt (Fin.castSucc l))) (pt (Fin.castSucc l)) := by
      fin_cases l
      · exact m2
      · exact m3
    rw [hw, m, ← hfar _ q1.2 l, p1hv7_Bi_B]
  exact (q3 (k2 0) (k2 1)).symm.trans (q2 (k1 0) (k1 1))

/-! ## 3. The local chart into the model -/

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-- **The twisted chart as a uniformizer on a larger full subcategory.** -/
abbrev p1hvLift {β : ℝ → ℝ} (hβ : IsCutoff β) (hT : p1hhOb C hβ h ⊆ ⋃ i, Ob i) :
    (t4gCat Ob haut).Uniformizer := t4gLiftU hT (p1hhUnif C hβ h h1 hL)

include hσ hr in
/-- **The twisted chart on the chain has a local chart into the model at a smooth centre at every
point with `a₁, a₂ ≠ 0`.** -/
theorem p1hv8_chartAt (hT : p1hhOb C β₀ h ⊆ ⋃ i, Ob i)
    (q : (p1hvLift h1 hL h β₀ (haut := haut) hT).O) (h₁ : q.down.1.1.1 ≠ 0)
    (h₂ : q.down.1.1.2 ≠ 0) :
    ∃ C', P1gcChartAt C' (p1hvLift h1 hL h β₀ (haut := haut) hT) q := by
  obtain ⟨C', v₀, M⟩ := p1hv8_mc h1 hL hσ h hr q.down.2 h₁ h₂ C.δ C.h0 C.hmono
  have hA : IsOpen {z : ET 0 | z.1.1 ≠ 0 ∧ z.1.2 ≠ 0} :=
    (isOpen_ne_fun (continuous_fst.comp continuous_fst) continuous_const).inter
      (isOpen_ne_fun (continuous_snd.comp continuous_fst) continuous_const)
  obtain ⟨R, hR, W, τ, Z, g, h1W, h1Z, hτ, hτr, hg, hgr⟩ := p1hu7_loc (d := C.δ 0)
    (p1hh_isScRetract C β₀ D) (p1hhO0 C β₀ D) (q₀ := q) M hA ⟨h₁, h₂⟩
    (ob := fun q => p1hhObj h q.down) fun q hq R z hz =>
      p1hv7_rep hL h q.down hq.1 hq.2
        (fun y => by rw [← hz]; exact p1hk8E_hemi _ y)
        (by rw [← hz]; exact p1hk8E_cont z.down.1) (by rw [← hz]; exact p1hk8E_rep z.down.1)
  have : Subsingleton (p1hvLift h1 hL h β₀ (haut := haut) hT).G :=
    inferInstanceAs (Subsingleton PUnit)
  exact ⟨C', R, hR, p1g30_locChart_of_inv (p1ggc_rep_uniq R) (p1ggc_rep_iso R) h1W hτ hτr h1Z hg
    hgr⟩

/-! ## 4. The comparison at glued points -/

include hσ hr in
/-- **At a point with `a₁, a₂ ≠ 0` the twisted chart is locally comparable** with every chart of
any category which has at the other point a local chart into a smooth model. -/
theorem p1hv8_locAt_of_chart {Φ : (t4gCat Ob haut).Uniformizer}
    (q : (p1hhUnif C β₀ h h1 hL).O) (h₁ : q.down.1.1.1 ≠ 0) (h₂ : q.down.1.1.2 ≠ 0) (q' : Φ.O)
    (hi : Nonempty (StableMap.Iso ((p1hhUnif C β₀ h h1 hL).obj q).1 (Φ.obj q').1))
    (hc : ∃ C', P1gcChartAt C' Φ q') :
    P1zfLocAt (p1hhUnif C β₀ h h1 hL).P (fun q => ((p1hhUnif C β₀ h h1 hL).obj q).1) Φ.P
      (fun q => (Φ.obj q).1) q q' := by
  have k₁ : p1hhOb C β₀ h ⊆ ⋃ _ : Unit, p1hhOb C β₀ h := subset_iUnion (fun _ : Unit => _) ()
  have a₁ : ∀ α ∈ ⋃ _ : Unit, p1hhOb C β₀ h,
      ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := fun α hα =>
    p1hh_haut C β₀ h α (iUnion_const (ι := Unit) (p1hhOb C β₀ h) ▸ hα)
  exact p1zf_locAt_of_charts (Φ₁ := p1hvLift h1 hL h β₀ (haut := a₁) k₁) (Φ₂ := Φ) hi
    (p1hv8_chartAt h1 hL hσ h hr k₁ q h₁ h₂) hc

/-- An object of the chart without nodes is over `a₁, a₂ ≠ 0`. -/
lemma p1hv8_ne_of_iso {β : ℝ → ℝ} {hβ : IsCutoff β} (x : p1hhO C hβ D)
    {α : StableMap omS2 3 3 (C.δ 0)} (hα : α.dom.nodes = ∅) (f : (p1hhObj h x).Iso α) :
    x.1.1.1 ≠ 0 ∧ x.1.1.2 ≠ 0 := by
  classical
  have h2 := p1hhObj_ncard h x
  rw [p1cd_nodes_ncard f.φ, hα, ncard_empty] at h2
  constructor <;> intro e <;> rw [if_pos e] at h2 <;> omega

include hσ hr in
/-- **A twisted chart on the chain and a smooth chart are locally comparable**, for all smooth
centres, weights and radii. -/
theorem p1hv8_Csm (K : P1hsCen) {R : ℝ} (hR : 0 < R) :
    P1zfLoc (p1hhUnif C β₀ h h1 hL).P (fun q => ((p1hhUnif C β₀ h h1 hL).obj q).1)
      (p1hsUnif K hR (C.δ 0)).P (fun q => ((p1hsUnif K hR (C.δ 0)).obj q).1) := fun q q' hi => by
  have k₂ : p1hsOb K R (C.δ 0) ⊆ ⋃ _ : Unit, p1hsOb K R (C.δ 0) :=
    subset_iUnion (fun _ : Unit => _) ()
  have a₂ : ∀ α ∈ ⋃ _ : Unit, p1hsOb K R (C.δ 0), ∀ g : StableMap.Iso α α,
      g = StableMap.Iso.refl α := fun α hα =>
    p1hs_haut K R (C.δ 0) α (iUnion_const (ι := Unit) (p1hsOb K R (C.δ 0)) ▸ hα)
  obtain ⟨h₁, h₂⟩ := p1hv8_ne_of_iso h q.down rfl hi.some
  exact p1hv8_locAt_of_chart h1 hL hσ h hr (Φ := p1hsLift (haut := a₂) K hR k₂) q h₁ h₂ q' hi
    ⟨_, p1hs_chartAt K hR k₂ q'⟩

end Chart

end GWMemoir
