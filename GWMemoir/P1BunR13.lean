import GWMemoir.P1BunR12
import GWMemoir.P1NCa21
import GWMemoir.P1BunWa12

/-!
# The fibre maps along a lift near one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), (4.18) (p. 116), Theorem 2.57 and Theorem 1.12, for the charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])` near an object with one node.

* **`p1brc13_core`**: for a lift `P1ncLift` near a point with vanishing gluing parameter, whose two
  sides have the near and far interfaces, there are sc-smooth fibre maps `T(q)` which represent the
  pull-backs of the glued forms along the isomorphisms;
* `p1brc13_WC`: the pair of a corner chart in the form of the lifts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

section Mono

variable {C : NTChart sphTree2 ntCentre2}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hD : P1NDense hA C.δ C.h0 C.hmono}
  {V V₂ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W W₂ : ScBanach}
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {m₀ : ℕ} {X : NodalSurface m₀} {Y : ScBanach} {Rp : Form E2 X → Y 0 → Prop}
  {An : Form E2 X → Prop} {Wq : (parDom V W) 0 → twoSpheres.S → S2}
  {Fm : (parDom V W) 0 → Form E2 X → Form E2 twoSpheres}
  {x : (parDom V W) 0 → (p1NEuSc hA C.δ C.h0 C.hmono hD) 0}

/-- The source interface along a map of the parameters. -/
lemma P1brcIn.pre {In : ScOperator Y (ntFib C)} {G : Set ((parDom V W) 0)}
    {G₂ : Set ((parDom V₂ W₂) 0)} {f : (parDom V₂ W₂) 0 → (parDom V W) 0} (hf : MapsTo f G₂ G)
    (H : P1brcIn C hA hD Y Rp An G Wq Fm x In) :
    P1brcIn C hA hD Y Rp An G₂ (fun q => Wq (f q)) (fun q => Fm (f q)) (fun q => x (f q)) In where
  wl q hq := H.wl _ (hf hq)
  wr q hq := H.wr _ (hf hq)
  inp F w hF hw := by
    obtain ⟨μ, h1, h2, h3⟩ := H.inp F w hF hw
    exact ⟨μ, h1, h2, fun q hq => h3 _ (hf hq)⟩

/-- The target interface along a map of the parameters. -/
lemma P1brcOu.pre {Out : ScOperator (ntFib C) Y} {G : Set ((parDom V W) 0)}
    {G₂ : Set ((parDom V₂ W₂) 0)} {f : (parDom V₂ W₂) 0 → (parDom V W) 0} (hf : MapsTo f G₂ G)
    (H : P1brcOu C hA hD Y Rp G Wq Fm x Out) :
    P1brcOu C hA hD Y Rp G₂ (fun q => Wq (f q)) (fun q => Fm (f q)) (fun q => x (f q)) Out where
  wl q hq := H.wl _ (hf hq)
  wr q hq := H.wr _ (hf hq)
  out μ w hw := by
    obtain ⟨F, h1, h2⟩ := H.out μ w hw
    exact ⟨F, h1, fun q hq => h2 _ (hf hq)⟩

end Mono

section Core

variable (C : NTChart sphTree2 ntCentre2) (hC1 : ∀ o, C.A.s0 o = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (GS : GlueData As)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {Bt : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck Bt)
  (hDB : P1NDense hB C.δ C.h0 C.hmono) (hGB : GlueCharts Bt) (hsB : ∀ j, Bt.s0 j = 1)
  {V₀ : Type} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀] {W₀ : ScBanach}

set_option hygiene false in
local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "EB" => p1NEuSc hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "SS" => (parDom V₀ W₀) 0

variable {κ κ' : p1Conf3} {U : Set SS} {s₀ : SS} {a c : SS → ℂ} {V u : SS → S2 → S2}
  {e f : p1Conf3} {c₀' : ℂ} {P : SS → ℂ × P1tcW} {c' : SS → ℂ} {V' u' : SS → S2 → S2}
  {x : SS → (EA) 0} {x' : SS → (EB) 0}
  {m₁ m₂ : ℕ} {X : NodalSurface m₁} {X' : NodalSurface m₂} {Y Y' : ScBanach}
  {Rp : Form E2 X → Y 0 → Prop} {An : Form E2 X → Prop}
  {Rp' : Form E2 X' → Y' 0 → Prop} {An' : Form E2 X' → Prop}
  {Wq Wq' : SS → twoSpheres.S → S2} {Fm : SS → Form E2 X → Form E2 twoSpheres}
  {Fm' : SS → Form E2 X' → Form E2 twoSpheres}
  {In : ScOperator Y (ntFib C)} {Out' : ScOperator (ntFib C) Y'}

include hC1 hAs GS hG hs1 hGB hsB in
/-- **The fibre maps along a lift near one node**, representing the pull-backs of the glued forms
along the isomorphisms of the objects. -/
theorem p1brc13_core
    (L : P1ncLift (S := parDom V₀ W₀) κ κ' U s₀ a c V u e f c₀' P c' V' u')
    (ha0 : a s₀ = 0) (has : IsScSmooth (E := parDom V₀ W₀) (F := ScBanach.const ℂ) U a)
    (hxs : IsScSmooth (E := parDom V₀ W₀) (F := EA) U x)
    (hxs' : IsScSmooth (E := parDom V₀ W₀) (F := EB) U x')
    (hW : ∀ s ∈ U, Wq s = P1ncPair (V s) (u s) (c s))
    (hW' : ∀ s ∈ U, Wq' s = P1ncPair (V' s) (u' s) (c' s))
    {r : ℝ} (hr0 : 0 < r) (hr : P1bwtRad hA C.δ C.h0 C.hmono hD As (x s₀) r)
    (hr' : P1bwtRad hB C.δ C.h0 C.hmono hDB As (x' s₀) r)
    (hsm : ∀ᶠ y in 𝓝 (x s₀), P1bxSmN C.δ C.h0 C.hmono hA hD y)
    (Ns : P1brcIn C hA hD Y Rp An U Wq Fm x In)
    (Nt : P1brcOu C hB hDB Y' Rp' U Wq' Fm' x' Out')
    (Fs : ∀ t < 1, P1brcFar C hAs Y Rp An Wq Fm s₀ t)
    (Ft : ∀ t < 1, P1brcFar C hAs Y' Rp' An' Wq' Fm' s₀ t)
    (hRadd : ∀ F₁ F₂ w₁ w₂, Rp' F₁ w₁ → Rp' F₂ w₂ → Rp' (F₁ + F₂) (w₁ + w₂))
    (hFadd : ∀ q F₁ F₂, Fm' q (F₁ + F₂) = Fm' q F₁ + Fm' q F₂) :
    ∃ (G : Set SS) (T : SS → Y 0 →L[ℝ] Y' 0), IsOpen G ∧ s₀ ∈ G ∧ G ⊆ U ∧
      P1BvFib G T ∧ ∀ q ∈ G, ∀ (F : Form E2 X) (w : Y 0), An F → Rp F w →
        ∃ F' : Form E2 X', Rp' F' (T q w) ∧
          ∀ {l l' : Fin 3 → Fin 3}, P1ncLab f l l' → ∀ {d : ℝ} {α α' : StableMap omS2 3 3 d},
            (∀ g g' : α.Iso α', g = g') → ∀ {ζ : Form E2 α.dom},
              P1brcOut κ (a q) (Wq q) l α (Fm q F) ζ → ∀ g : α.Iso α',
                P1brcInt κ' (P q).1 (Wq' q) l' α' (Fm' q F') (g.symm.φ.pullbackForm ζ) := by
  obtain ⟨h₁, G, B, N, Ψp, Ψm, Hr, hs₀, hGU, hHr, H, hDh, hrel, hcj⟩ :=
    p1brc_exists_tr C hA hD hB hDB L ha0 has hxs hxs'
      (fun s hs y hy => (Ns.wl s hs y hy).trans (congrFun (hW s hs) _))
      (fun s hs y => (Ns.wr s hs y).trans (congrFun (hW s hs) _))
      (fun s hs y hy => (Nt.wl s hs y hy).trans (congrFun (hW' s hs) _))
      (fun s hs y => (Nt.wr s hs y).trans (congrFun (hW' s hs) _))
  obtain ⟨b₀, hbs, hb₀, -⟩ := p1ng1_exists_bg hA C.δ C.h0 C.hmono (hs1 _) (hs1 _) C.hδ
  have Ns' : P1brcIn C hA hD Y Rp An G Wq Fm x In := Ns.pre (f := fun q => q) fun q hq => hGU hq
  have Nt' : P1brcOu C hB hDB Y' Rp' G Wq' Fm' x' Out' :=
    Nt.pre (f := fun q => q) fun q hq => hGU hq
  obtain ⟨G', T, hG', hsG', hG'G, hT, HT⟩ := p1brc_exists_T C hC1 hAs GS hA hD hG hs1 hB hDB hGB
    hsB H hb₀ hbs hr0 hs₀ ha0 hr hr' hsm hHr Ns' Nt' Fs Ft hDh
    (fun q hq z => by rw [hW q (hGU hq), hW' q (hGU hq)]; exact hrel q hq z) hcj hRadd hFadd
  refine ⟨G', T, hG', hsG', hG'G.trans hGU, hT, fun q hq F w hF hw => ?_⟩
  have hqU := hGU (hG'G hq)
  obtain ⟨F', hF', h1, h2⟩ := HT q hq F w hF hw
  refine ⟨F', hF', fun {l l'} hl {d α α'} huniq {ζ} hζ g => ?_⟩
  rw [hW q hqU] at h1 h2 hζ
  rw [hW' q hqU] at h1 ⊢
  exact p1brc10_lift L hqU hl huniq h1 h2 hζ g

end Core

/-- **The pair of a corner chart** in the form of the lifts. -/
lemma p1brc13_WC (C : NTChart chain3 ntCentre3) (q : (parDom (ℂ × ℂ) (ntEuSc C)) 0) :
    p1brcWC C q = P1ncPair (p1nc1V q.1.1 q.2) (p1nc1U q.2) (nodeSa_c q.1.1) := by
  rw [p1nc1_pair_eq, ← p1buc9_U]

/-- **The pair of a chart with one node** in the form of the lifts. -/
lemma p1brc13_WN (η : Section E2 twoSpheres) : p1bxPre η =
    P1ncPair (fun y => p1NPre p1NLoc η (Sum.inl y)) (fun y => p1NPre p1NLoc η (Sum.inr y)) 1 :=
  (p1ncPair_one _).symm

/-- Representatives add up. -/
lemma p1brc13_Radd {k : ℕ} {T : SphTree k} {m : NTCentre T} (C : NTChart T m)
    (F₁ F₂ : Form E2 T.X) (w₁ w₂ : (ntFib C) 0)
    (h1 : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) F₁ w₁.1)
    (h2 : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) F₂ w₂.1) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (F₁ + F₂)
      (w₁ + w₂).1 := by
  exact h1.add h2

lemma p1brc13_OmAdd (η : Section E2 twoSpheres) (F₁ F₂ : Form E2 twoSpheres) :
    p1bucOm η (F₁ + F₂) = p1bucOm η F₁ + p1bucOm η F₂ := by
  funext y
  rcases y with y | y
  · exact ContinuousLinearMap.comp_add _ _ _
  · exact ContinuousLinearMap.comp_add _ _ _

end GWMemoir
