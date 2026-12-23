import Curvature.Optical.FixedFace.Ordinary.Shear

/-!
# The signed equations in screen components

For `st:first-optical:fixed-ordinary:energy`. At an interior point of the slab and for every
orthonormal screen pair, the Riccati, torsion, Codazzi, incoming shear, mass and lapse rows are
identities between the components of the slab fields. The curl row is written with the curvature
component `R(e₁,e₂,B,L)`, so no orientation enters.
-/

open Filter Function Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open AngularGeometry (one one_apply two two_apply)
open AngularGeometry.NormalSlab
open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Projection
open Tensor (oneFormEquiv)
open scoped NormalFoliation

local notation "𝓐" => 𝓘(ℝ,ℝ × ChartSpace)
local notation "β₀" => Module.finBasis ℝ (ℝ × ChartSpace)

/-! ## Screen operations in an orthonormal basis -/

section Operations

variable {E M κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [Fintype κ] [DecidableEq κ]
    {g : ∀ p : M, TangentSpace 𝓘(ℝ,E) p →L[ℝ] TangentSpace 𝓘(ℝ,E) p →L[ℝ] ℝ}
    {hg : SmoothMetric 𝓘(ℝ,E) g} {U : Set M} (s : ScreenField hg U) {p : M}

set_option backward.isDefEq.respectTransparency false

theorem sharp_sum (hp : p ∈ U) {e : Basis κ ℝ (s.fibre p).plane}
    (he : Observer.OrthoFrame (s.fibre p).gamma e) (w : Tensor.Field E M 0 1) :
    s.sharp w p = ∑ i, oneFormEquiv _ (w p) (e i).val • (e i).val := by
  let x : (s.fibre p).plane := ⟨_,s.sharp_mem hp w⟩
  have h (i) : e.repr x i = oneFormEquiv _ (w p) (e i).val :=
    (he.coord x i).symm.trans (s.sharp_pair w (e i))
  have hs := congrArg (s.fibre p).plane.subtype (e.sum_repr x)
  simp only [map_sum,map_smul,h] at hs
  exact hs.symm

theorem pair_covectors (hp : p ∈ U) {e : Basis κ ℝ (s.fibre p).plane}
    (he : Observer.OrthoFrame (s.fibre p).gamma e) (F G : Tensor.Field E M 0 1) :
    s.pair F G p = ∑ i, oneFormEquiv _ (F p) (e i).val * oneFormEquiv _ (G p) (e i).val := by
  rw [s.pair_sharp hp,sharp_sum s hp he,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem dot_components (hp : p ∈ U) {e : Basis κ ℝ (s.fibre p).plane}
    (he : Observer.OrthoFrame (s.fibre p).gamma e) (F : Tensor.Field E M 0 2)
    (w : Tensor.Field E M 0 1) (x : (s.fibre p).plane) :
    letI := tangent_finite 𝓘(ℝ,E) p
    oneFormEquiv _ (s.dot F w p) x.val =
      ∑ i, Optical.bilinear (F p) x.val (e i).val * oneFormEquiv _ (w p) (e i).val := by
  letI := tangent_finite 𝓘(ℝ,E) p
  rw [s.dot_apply,sharp_sum s hp he,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

end Operations

namespace Charts

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (q : Interior B)

theorem interior_four (X Y Z W : ChartPoint) :
    B.product.ambient.smooth.four q X Y Z W = B.four (slabPoint q) X Y Z W :=
  (B.product.four_ambient (p := slabPoint q) q.1.property X Y Z W).trans
    (B.product_four _ _ _ _ _)

/-- Values of a derivative on a screen pair. -/
theorem derivative_on_pair {r : ℕ} {F : Tensor.Field (ℝ × ChartSpace) (Interior B) 0 r}
    {R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ} (hF : C.signed.screen.IsForm β₀ F)
    (h : C.Represents F R) (hR : ContDiffOn ℝ ∞ R (Lapse.slab S))
    {Z : TangentField (ℝ × ChartSpace) (Interior B)} {Z' : ChartPoint → ChartPoint}
    (hZ : ∀ q, Z q = Z' (slabPoint q)) {f : Fin 2 → ChartSpace}
    (hf : ScreenPair (B.g (slabPoint q)) (V B C.U (slabPoint q)) f) (w : Fin r → Fin 2) :
    value (C.signed.screen.derivative β₀ Z F q) (fun i => ((0,f (w i)) : ChartPoint)) =
      C.nablaP R (slabPoint q) (Z' (slabPoint q)) fun i => f (w i) :=
  (C.derivative_represents β₀ hF h hR hZ).on_screen q fun i => hf.normal (w i)

variable {f : Fin 2 → ChartSpace}
  (hf : ScreenPair (B.g (slabPoint q)) (V B C.U (slabPoint q)) f)

local notation "𝔭" => slabPoint q
local notation "χ" => C.nullForm (slabPoint q)
local notation "χb" => C.incomingForm (slabPoint q)
local notation "𝓛" => L B C.U (slabPoint q)
local notation "𝓑" => Lbar B C.U (slabPoint q)

include hf

theorem two_on_pair {F : Tensor.Field (ℝ × ChartSpace) (Interior B) 0 2}
    {Q : ChartPoint → Form ChartSpace} (hF : C.signed.screen.IsForm β₀ F)
    (h : C.Represents F fun y => two (Q y)) (hQ : ContDiffOn ℝ ∞ Q (Lapse.slab S))
    {Z : TangentField (ℝ × ChartSpace) (Interior B)} {Z' : ChartPoint → ChartPoint}
    (hZ : ∀ q, Z q = Z' (slabPoint q)) (i j : Fin 2) : letI := tangent_finite 𝓐 q
    Optical.bilinear (C.signed.screen.derivative β₀ Z F q) ((0,f i) : ChartPoint)
      ((0,f j) : ChartPoint) = C.nablaP (fun y => two (Q y)) 𝔭 (Z' 𝔭) ![f i,f j] := by
  letI := tangent_finite 𝓐 q
  have h₁ := C.derivative_on_pair q hF h (two_smooth hQ) hZ hf ![i,j]
  rw [value_two] at h₁
  refine h₁.trans (congrArg _ ?_)
  funext l
  fin_cases l <;> rfl

theorem one_on_pair {F : Tensor.Field (ℝ × ChartSpace) (Interior B) 0 1}
    {a : ChartPoint → ChartSpace →L[ℝ] ℝ} (hF : C.signed.screen.IsForm β₀ F)
    (h : C.Represents F fun y => one (a y)) (ha : ContDiffOn ℝ ∞ a (Lapse.slab S))
    {Z : TangentField (ℝ × ChartSpace) (Interior B)} {Z' : ChartPoint → ChartPoint}
    (hZ : ∀ q, Z q = Z' (slabPoint q)) (i : Fin 2) :
    oneFormEquiv _ (C.signed.screen.derivative β₀ Z F q) ((0,f i) : ChartPoint) =
      C.nablaP (fun y => one (a y)) 𝔭 (Z' 𝔭) ![f i] := by
  letI := tangent_finite 𝓐 q
  have h₁ := C.derivative_on_pair q hF h (one_smooth ha) hZ hf ![i]
  rw [value_one] at h₁
  refine h₁.trans (congrArg _ ?_)
  funext l
  fin_cases l
  rfl

/-- The components of `χ̲`. -/
theorem chiBar_on_pair (i j : Fin 2) : letI := tangent_finite 𝓐 q
    Optical.bilinear (C.signed.chiBar q) ((0,f i) : ChartPoint) ((0,f j) : ChartPoint) =
      χb (f i) (f j) := by
  letI := tangent_finite 𝓐 q
  obtain ⟨e,hb,he⟩ := C.signed_basis q hf
  have h := C.signed.chiBar_eq (mem_univ q) (e i) (e j)
  rw [hb,hb,(C.fields_on_pair q hf i j).1,(C.fields_on_pair q hf i j).2.1] at h
  exact h

/-- The Riccati row. -/
theorem row_riccati (i j : Fin 2) :
    C.nablaP (fun y => two (C.nullForm y)) 𝔭 𝓛 ![f i,f j] =
      -(∑ l, χ (f i) (f l) * χ (f l) (f j)) - C.deltaMinus 𝔭 * χ (f i) (f j) -
        B.four 𝔭 𝓛 (0,f i) 𝓛 (0,f j) := by
  letI := tangent_finite 𝓐 q
  obtain ⟨e,hb,he⟩ := C.signed_basis q hf
  have h := (C.signed.signed_riccati_apply β₀ (mem_univ q) he (e i) (e j)).1
  have hχ (i j) := (C.fields_on_pair q hf i j).1
  simp only [hb,hχ,interior_four,signed_d,signed_L] at h
  exact (C.two_on_pair q hf (C.signed.phase.isForm_chi β₀) C.chi_represents C.nullForm_smooth
    C.signed_L i j).symm.trans h

/-- The torsion row. -/
theorem row_torsion (i : Fin 2) :
    C.nablaP (fun y => one (C.zeta y)) 𝔭 𝓛 ![f i] =
      -(B.four 𝔭 (0,f i) 𝓛 𝓑 𝓛 / 2) -
        ∑ l, χ (f i) (f l) * (C.zeta 𝔭 (f l) + C.kappaBar 𝔭 (f l)) := by
  letI := tangent_finite 𝓐 q
  obtain ⟨e,hb,he⟩ := C.signed_basis q hf
  have h := congrArg (fun F => oneFormEquiv _ F (e i).val)
    (C.signed.outgoing_torsion β₀ (mem_univ q))
  have hβ := C.signed.beta_apply (e i)
  have hd := dot_components C.signed.screen (mem_univ q) he C.signed.chi
    (C.signed.zeta - C.signed.zetaBar) (e i)
  simp only [map_sub,map_neg,LinearMap.sub_apply,LinearMap.neg_apply] at h
  rw [hd,hβ] at h
  have hz (l) : oneFormEquiv _ ((C.signed.zeta - C.signed.zetaBar) q) ((0,f l) : ChartPoint) =
      C.zeta 𝔭 (f l) + C.kappaBar 𝔭 (f l) := by
    rw [Pi.sub_apply,map_sub,LinearMap.sub_apply,Negative.zetaBar,Pi.neg_apply,map_neg,
      LinearMap.neg_apply,(C.fields_on_pair q hf l l).2.2.2.2.2,
      (C.fields_on_pair q hf l l).2.2.2.2.1,sub_neg_eq_add]
  have hχ (i j) := (C.fields_on_pair q hf i j).1
  simp only [hz,hb,hχ,interior_four,signed_L,signed_B] at h
  exact (C.one_on_pair q hf (C.signed.isForm_zeta β₀) C.zeta_represents C.zeta_smooth
    C.signed_L i).symm.trans h

/-- The components of the trace free shears. -/
theorem shears_on_pair (i j : Fin 2) : letI := tangent_finite 𝓐 q
    Optical.bilinear (C.signed.chiHat q) ((0,f i) : ChartPoint) ((0,f j) : ChartPoint) =
      C.shearHat 𝔭 (f i) (f j) ∧
    Optical.bilinear (C.signed.chiBarHat q) ((0,f i) : ChartPoint) ((0,f j) : ChartPoint) =
      χb (f i) (f j) - (∑ l, χb (f l) (f l)) / 2 * (if i = j then 1 else 0) ∧
    C.signed.tauBar q = ∑ l, χb (f l) (f l) := by
  letI := tangent_finite 𝓐 q
  obtain ⟨e,hb,he⟩ := C.signed_basis q hf
  have ht : C.signed.tauBar q = ∑ l, χb (f l) (f l) := by
    refine (C.signed.screen.trace_sum (mem_univ q) he C.signed.chiBar).trans ?_
    exact Finset.sum_congr rfl fun l _ => by rw [hb,C.chiBar_on_pair q hf]
  refine ⟨?_,?_,ht⟩
  · have h := C.chiHat_represents.on_screen q (w := ![f i,f j])
      (fun l => by fin_cases l <;> exact hf.normal _)
    rw [value_two] at h
    exact h
  · have h := C.signed.screen.traceFree_apply C.signed.dimension_four C.signed.chiBar (e i) (e j)
    rw [hb,hb,C.chiBar_on_pair q hf] at h
    refine h.trans ?_
    have hg : (C.signed.screen.fibre q).gamma (e i) (e j) = if i = j then 1 else 0 := he i j
    rw [hg]
    exact congrArg (fun x : ℝ => χb (f i) (f j) - x / 2 * _) ht

/-- The incoming shear row, with the symmetric trace free part written out. -/
theorem row_incoming (i j : Fin 2) :
    C.nablaP (fun y => two (C.shearHat y)) 𝔭 𝓑 ![f i,f j] =
      C.deltaPlus 𝔭 * C.shearHat 𝔭 (f i) (f j) -
        (∑ l, χb (f l) (f l)) / 2 * C.shearHat 𝔭 (f i) (f j) -
        C.tau 𝔭 / 2 * (χb (f i) (f j) - (∑ l, χb (f l) (f l)) / 2 * (if i = j then 1 else 0)) +
        2 * ((C.nablaP (fun y => one (C.zeta y)) 𝔭 (0,f i) ![f j] +
              C.zeta 𝔭 (f i) * C.zeta 𝔭 (f j) +
            (C.nablaP (fun y => one (C.zeta y)) 𝔭 (0,f j) ![f i] +
              C.zeta 𝔭 (f j) * C.zeta 𝔭 (f i))) / 2 -
          (∑ l, (C.nablaP (fun y => one (C.zeta y)) 𝔭 (0,f l) ![f l] +
            C.zeta 𝔭 (f l) * C.zeta 𝔭 (f l))) / 2 * (if i = j then 1 else 0)) := by
  letI := tangent_finite 𝓐 q
  obtain ⟨e,hb,he⟩ := C.signed_basis q hf
  have hT (i j) : Optical.bilinear (C.signed.torsionSource β₀ q) (e i).val (e j).val =
      C.nablaP (fun y => one (C.zeta y)) 𝔭 (0,f i) ![f j] + C.zeta 𝔭 (f i) * C.zeta 𝔭 (f j) := by
    have h₁ := C.signed.screen.gradient_apply β₀ C.signed.zeta (p := q)
      (fun _ => ((0,f i) : ChartPoint)) (by rw [← hb i]; exact (e i).property) (e j).val
    have h₂ := C.signed.screen.outer_apply C.signed.zeta C.signed.zeta (e i) (e j)
    have h₃ : Optical.bilinear (C.signed.torsionSource β₀ q) (e i).val (e j).val =
        Optical.bilinear (C.signed.torsionGradient β₀ q) (e i).val (e j).val +
          Optical.bilinear (C.signed.torsionSquare q) (e i).val (e j).val := by
      rw [bilinear_apply,bilinear_apply,bilinear_apply,Negative.torsionSource,Pi.add_apply,value,
        map_add]
    rw [h₃]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [hb,hb] at *
      exact h₁.trans (C.one_on_pair q hf (C.signed.isForm_zeta β₀) C.zeta_represents C.zeta_smooth
        (Z' := fun _ => (0,f i)) (fun _ => rfl) j)
    · refine h₂.trans ?_
      rw [hb,hb,(C.fields_on_pair q hf i i).2.2.2.2.2,(C.fields_on_pair q hf j j).2.2.2.2.2]
  have h := C.signed.incoming_shear_apply β₀ (mem_univ q) (e i) (e j)
  rw [C.signed.screen.stf_apply (mem_univ q) C.signed.dimension_four,
    C.signed.screen.trace_sum (mem_univ q) he] at h
  have hg : (C.signed.screen.fibre q).gamma (e i) (e j) = if i = j then 1 else 0 := he i j
  simp only [hT,hg,signed_nu,signed_tau,(C.shears_on_pair q hf i j).2.2] at h
  rw [hb,hb,(C.shears_on_pair q hf i j).1,(C.shears_on_pair q hf i j).2.1] at h
  exact (C.two_on_pair q hf (C.signed.phase.isForm_chiHat β₀) C.chiHat_represents
    C.shearHat_smooth C.signed_B i j).symm.trans h

end Charts
end Curvature.Optical.FixedFace
