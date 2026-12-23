import GWMemoir.P1Kd11

/-!
# The fibre maps near one node of a chart on the chain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), Theorem 2.55 (pp. 57–60) and Theorem 3.13 (p. 72).

A form on an object with at most one node is read on two spheres, resp. on the glued sphere, as
`dM_{T(y)}(W(y)) ∘ Φ(y)`, for any pair `(W, Φ)` of a map and a form on `S² ⊔ S²`.

* `P1kdNo`, `P1kdNi`: this reading along one, resp. every isomorphism with the normal form;
* `p1kd12_geo`: the pull-back of the glued forms along the isomorphism of two objects;
* **`p1kd12_core`**: the fibre maps along a lift near one node are the pull-back of the forms.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck MeasureTheory

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The forms on the objects -/

section Geo

variable {d : ℝ}

/-- **A form on an object, read on the normal form with one node and the labels `l`**, along some
isomorphism. -/
structure P1kdNo (T : P1hdTw twoSpheres) (l : Fin 3 → Fin 3) (a : ℂ) (W : twoSpheres.S → S2)
    (Φ : Form E2 twoSpheres) (α : StableMap omS2 3 3 d) (ζ : Form E2 α.dom) : Prop where
  zero : a = 0 → ∃ hz : P1NMarkAdm fun i => p1ncZ (l i), P1hnOut (p1NDomM _ hz) T.c W α Φ ζ
  ne : a ≠ 0 → ∃ hQ : Injective fun i => p1ncQ a (l i),
    P1hnOut (p1nmSph _ hQ) (p1hfC T a) (p1NGl stdCutoff a W) α (p1bucPf a W Φ) ζ

/-- The same along every isomorphism. -/
structure P1kdNi (T : P1hdTw twoSpheres) (l : Fin 3 → Fin 3) (a : ℂ) (W : twoSpheres.S → S2)
    (Φ : Form E2 twoSpheres) (α : StableMap omS2 3 3 d) (ζ : Form E2 α.dom) : Prop where
  zero : a = 0 → ∃ hz : P1NMarkAdm fun i => p1ncZ (l i), P1hnInt (p1NDomM _ hz) T.c W α Φ ζ
  ne : a ≠ 0 → ∃ hQ : Injective fun i => p1ncQ a (l i),
    P1hnInt (p1nmSph _ hQ) (p1hfC T a) (p1NGl stdCutoff a W) α (p1bucPf a W Φ) ζ

/-- The marked points of the normal form. -/
def P1kdAdm (l : Fin 3 → Fin 3) (a : ℂ) : Prop :=
  (a = 0 → P1NMarkAdm fun i => p1ncZ (l i)) ∧ (a ≠ 0 → Injective fun i => p1ncQ a (l i))

lemma P1kdAdm.of_nf {F : twoSpheres.S → S2} {E : S2 → S2} {a : ℂ} {l : Fin 3 → Fin 3}
    {α : StableMap omS2 3 3 d} (H : P1hkNF F E a l α) : P1kdAdm l a :=
  ⟨fun h => let ⟨hz, _⟩ := H.1 h; hz, fun h => let ⟨hQ, _⟩ := H.2 h; hQ⟩

variable {T T' : P1hdTw twoSpheres} {W W' : twoSpheres.S → S2} {a a' : ℂ} {f e c : p1Conf3}
  {l l' : Fin 3 → Fin 3} {α α' : StableMap omS2 3 3 d} {Φ Φ' : Form E2 twoSpheres}

/-- **The pull-back of the glued forms along the isomorphism of two objects.** -/
theorem p1kd12_geo (huniq : ∀ g g' : α.Iso α', g = g') (H : P1hwRel T T' W W' a a' f e c)
    (hl : P1ncLab f l l') (hl' : ‖a'‖ < 1 / 2) (hd : a ≠ 0 → P1kaDisc T T' e c a a')
    (hm' : P1kdAdm l' a')
    (h1 : ∀ z, p1bucPf a' W' Φ' z =
      p1hnRp a W Φ (p1hnGP a' (p1hn10Gm T T' e) (p1hn10Gg T T' c)) (p1bxMd e) z)
    (h2 : a' = 0 → ∀ w : S2, Φ' (Sum.inr w) =
      p1hnRm a W Φ (p1hnGM a' (p1hn10Gm T T' e) (p1hn10Gg T T' c)) (p1bxMd c) w)
    {ζ : Form E2 α.dom} (hζ : P1kdNo T l a W Φ α ζ) (g : α.Iso α') :
    P1kdNi T' l' a' W' Φ' α' (g.symm.φ.pullbackForm ζ) := by
  have hCi : ∀ j : Fin 3, j ≠ 2 → p1Mob c (pt j) = p1Mob f (pt j) := fun j hj => by
    fin_cases j
    · exact H.C0
    · exact H.C1
    · exact absurd rfl hj
  refine ⟨fun h0' => ?_, fun h0' => ?_⟩
  · have h0 := H.zero.2 h0'
    obtain ⟨hz, hO⟩ := hζ.zero h0
    have hz' := hm'.1 h0'
    obtain ⟨he, hf, r1, r2⟩ := H.rel_zero h0
    refine ⟨hz', ?_⟩
    subst h0 h0'
    refine p1hn10_geo_two huniq hz hz' he hf (fun i => ?_) r1 r2 (fun y => ?_) (fun y => ?_) hO g
    · rcases hl i with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
      · rw [e1, e2]; exact congrArg Sum.inl H.B0
      · rw [p1ncZ_ghost e1, p1ncZ_ghost e2]
        exact congrArg Sum.inr ((hCi _ e1).trans e3)
    · have h : p1bucPf 0 W' Φ' y = p1bucRp 0 W Φ
        (p1hnGP 0 (p1hn10Gm T T' e) (p1hn10Gg T T' c) y) (p1bxMd e) y := h1 y
      rw [p1hnGP_far (Or.inl rfl)] at h
      exact (p1buc6_far (W := W') (Φ := Φ') (Or.inl rfl)).symm.trans h
    · have h : Φ' (Sum.inr y) = p1bucRm 0 W Φ
        (p1hnGM 0 (p1hn10Gm T T' e) (p1hn10Gg T T' c) y) (p1bxMd c) y := h2 rfl y
      rw [p1hnGM_far hl' (Or.inl rfl)] at h
      exact h
  · have h0 : a ≠ 0 := fun h => h0' (H.zero.1 h)
    obtain ⟨hQ, hO⟩ := hζ.ne h0
    have hQ' := hm'.2 h0'
    obtain ⟨r1, r2⟩ := H.rel_ne h0
    refine ⟨hQ', p1hn10_geo_one huniq hQ hQ' (fun i => ?_) r1 (fun y => ?_) hO g⟩
    · rcases hl i with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
      · rw [e1, e2]; exact H.B0
      · rw [p1ncQ_ghost _ e1, p1ncQ_ghost _ e2, r2, hCi _ e1, e3]
    · obtain ⟨ρ, ρ', r, d1, d2, d3, d4, d5, d6, d7⟩ := hd h0
      have h : p1bucPf a' W' Φ' y = p1bucRp a W Φ
        (p1hnGP a' (p1hn10Gm T T' e) (p1hn10Gg T T' c) y) (p1bxMd e) y := h1 y
      have e1 : p1hnGP a' (p1hn10Gm T T' e) (p1hn10Gg T T' c) y =
          p1hnAut (p1hfC T a (p1Mob e y)) (p1hfC T' a' y) :=
        p1hn10_GP d1 d2 h0' hl' d3 d4 d5 d6 d7 r2 y
      rw [e1, p1buc7_Rp, p1buc6_Pm1 h0] at h
      exact h

end Geo

/-! ## 2. The fibre maps along a lift -/

section Core

variable (C : NTChart sphTree2 ntCentre2) (hC1 : ∀ o, C.A.s0 o = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (GS : GlueData As)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {Bt : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck Bt)
  (hDB : P1NDense hB C.δ C.h0 C.hmono) (hGB : GlueCharts Bt) (hsB : ∀ j, Bt.s0 j = 1)
  {V₀ : Type} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀] {W₀ : ScBanach}
  {Q R : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]

set_option hygiene false in
local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "EB" => p1NEuSc hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "SS" => (parDom V₀ W₀) 0

variable {T : Q → P1hdTw twoSpheres} {T' : R → P1hdTw twoSpheres} {Λ : Set Q} {Λ' : Set R}
  {ρ ρ' : ℝ} {U : Set SS} {s₀ : SS} {a : SS → ℂ} {l : SS → Q} {k : SS → R} {f : p1Conf3}
  {P : SS → ℂ × P1tcW} {x : SS → (EA) 0} {x' : SS → (EB) 0}
  {m₁ m₂ : ℕ} {X : NodalSurface m₁} {X' : NodalSurface m₂} {Y Y' : ScBanach}
  {Rp : Form E2 X → Y 0 → Prop} {An : Form E2 X → Prop}
  {Rp' : Form E2 X' → Y' 0 → Prop} {An' : Form E2 X' → Prop}
  {Wq Wq' : SS → twoSpheres.S → S2} {Fm : SS → Form E2 X → Form E2 twoSpheres}
  {Fm' : SS → Form E2 X' → Form E2 twoSpheres}
  {In : ScOperator Y (ntFib C)} {Out' : ScOperator (ntFib C) Y'}

include hC1 hAs GS hG hs1 hGB hsB in
/-- **The fibre maps along a lift near one node**, representing the pull-backs of the glued forms
along the isomorphisms of the objects. -/
theorem p1kd12_core (HT : P1hwTw T Λ ρ) (HT' : P1hwTw T' Λ' ρ')
    (L : P1kdLf (S := parDom V₀ W₀) T T' Λ Λ' U s₀ a l k f Wq Wq' P)
    (hxs : IsScSmooth (E := parDom V₀ W₀) (F := EA) U x)
    (hxs' : IsScSmooth (E := parDom V₀ W₀) (F := EB) U x')
    {r : ℝ} (hr0 : 0 < r) (hr : P1bwtRad hA C.δ C.h0 C.hmono hD As (x s₀) r)
    (hr' : P1bwtRad hB C.δ C.h0 C.hmono hDB As (x' s₀) r)
    (hsm : ∀ᶠ y in 𝓝 (x s₀), P1bxSmN C.δ C.h0 C.hmono hA hD y)
    (Ns : P1brcIn C hA hD Y Rp An U Wq Fm x In)
    (Nt : P1brcOu C hB hDB Y' Rp' U Wq' Fm' x' Out')
    (Fs : ∀ t < 1, P1brcFar C hAs Y Rp An Wq Fm s₀ t)
    (Ft : ∀ t < 1, P1brcFar C hAs Y' Rp' An' Wq' Fm' s₀ t)
    (hRadd : ∀ F₁ F₂ w₁ w₂, Rp' F₁ w₁ → Rp' F₂ w₂ → Rp' (F₁ + F₂) (w₁ + w₂))
    (hFadd : ∀ q F₁ F₂, Fm' q (F₁ + F₂) = Fm' q F₁ + Fm' q F₂) :
    ∃ (G : Set SS) (K : SS → Y 0 →L[ℝ] Y' 0), IsOpen G ∧ s₀ ∈ G ∧ G ⊆ U ∧
      P1BvFib G K ∧ ∀ q ∈ G, ∀ (F : Form E2 X) (w : Y 0), An F → Rp F w →
        ∃ F' : Form E2 X', Rp' F' (K q w) ∧
          ∀ {m m' : Fin 3 → Fin 3}, P1ncLab f m m' → ∀ {d : ℝ} {α α' : StableMap omS2 3 3 d},
            (∀ g g' : α.Iso α', g = g') → P1kdAdm m' (P q).1 → ∀ {ζ : Form E2 α.dom},
              P1kdNo (T (l q)) m (a q) (Wq q) (Fm q F) α ζ → ∀ g : α.Iso α',
                P1kdNi (T' (k q)) m' (P q).1 (Wq' q) (Fm' q F') α' (g.symm.φ.pullbackForm ζ) := by
  obtain ⟨g₀, Λg, h₁, G, B, N, Ψp, Ψm, Hr, hs₀, hGU, hHr, Tm, H, hDh, hrel, hcj, hdisc⟩ :=
    p1kd11_exists_rtr C hA hD hB hDB HT HT' L hxs hxs' Ns.wl Ns.wr Nt.wl Nt.wr
  obtain ⟨b₀, hbs, hb₀, -⟩ := p1ng1_exists_bg hA C.δ C.h0 C.hmono (hs1 _) (hs1 _) C.hδ
  have Ns' : P1brcIn C hA hD Y Rp An G Wq Fm x In := Ns.pre (f := fun q => q) fun q hq => hGU hq
  have Nt' : P1brcOu C hB hDB Y' Rp' G Wq' Fm' x' Out' :=
    Nt.pre (f := fun q => q) fun q hq => hGU hq
  have ha0 : a s₀ = 0 := (L.rel s₀ L.mem).zero.2 L.P_zero
  obtain ⟨G', K, hG', hsG', hG'G, hK, HK⟩ := p1hn6_exists_T C hC1 hAs GS hA hD hG hs1 hB hDB hGB
    hsB H Tm hb₀ hbs hr0 hs₀ ha0 hr hr' hsm hHr Ns' Nt' Fs Ft hDh hrel hcj hRadd hFadd
  refine ⟨G', K, hG', hsG', hG'G.trans hGU, hK, fun q hq F w hF hw => ?_⟩
  obtain ⟨F', hF', h1, h2⟩ := HK q hq F w hF hw
  exact ⟨F', hF', fun {m m'} hl {d α α'} huniq hm' {ζ} hζ g => p1kd12_geo huniq
    (L.rel q (hGU (hG'G hq))) hl (H.neck.lt_half' q (hG'G hq)) (hdisc q (hG'G hq)) hm' h1 h2 hζ g⟩

end Core

end GWMemoir
