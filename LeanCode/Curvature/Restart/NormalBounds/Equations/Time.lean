import Curvature.Restart.NormalBounds.Equations.Spatial

/-!
# Evolution in a fixed chart on every retained time

For `st:fd204-2:normal-bounds`, restrict the derivative from the
original clock interval to the germ of `[0,∞)`. This includes the
right derivative at zero without making any assumption at b.
-/

open Set Filter IsManifold Manifold Module
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Development
open Harmonic (X metricMatrix)
open Temporal (Leaf)
open ClassicalLapse (EndData)
open Weighted (exterior)
open Restart.Exterior (Joint Evolution Terminal Slice kNormSq kSquare nHess)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "R₁" => 𝓘(ℝ,ℝ)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u
variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E K} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) (hd : d.Smooth) (H : EndData D)
    {b Λ A : ℝ}


namespace EndEquations

open RicciCoordinates (ricci)

private theorem deriv_right {U : Set ℝ} (h : Ico 0 b ⊆ U)
    {r : ℝ} (hr : r ∈ Ico 0 b) {f : ℝ → ℝ} {a : ℝ}
    (hd : HasDerivWithinAt f a U r) :
    derivWithin f (Ici 0) r = a := by
  have hn : U ∈ 𝓝[Ici 0] r := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds hr.2)] with t ht ht' using h ⟨ht,ht'⟩
  exact (hd.mono_of_mem_nhdsWithin hn).derivWithin (uniqueDiffOn_Ici _ _ hr.1)

theorem square_matrix (s : J) {x : X} (hx : x ∈ H.Φ.target) (i j : Fin 3) :
    let G := d.endG H s.val
    let L := d.endK H s.val
    (L x * (G x)⁻¹ * L x) i j = kSquare G L i j x := by
  intro G L
  have he : (L x).IsSymm := WaveAtlas.second_symmetric (d.labelledDatum s) H.atlas hx
  rw [Matrix.mul_assoc,Matrix.mul_apply,kSquare]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [he.apply c j]
  ring

theorem metric_time (hJ : Ico 0 b ⊆ J.carrier) {r : ℝ} (hr : r ∈ Ico 0 b)
    {x : X} (hx : x ∈ H.Φ.target) (i j : Fin 3) :
    derivWithin (fun s => d.endG H s x i j) (Ici 0) r =
      -2 * d.endN H r x * d.endK H r x i j :=
  deriv_right hJ hr (d.product.metric_time d.space H.atlas (z := (r,x)) ⟨hJ hr,hx⟩ i j)

theorem second_time (hJ : Ico 0 b ⊆ J.carrier) {r : ℝ} (hr : r ∈ Ico 0 b)
    {x : X} (hx : x ∈ H.Φ.target) (i j : Fin 3) :
    derivWithin (fun s => d.endK H s x i j) (Ici 0) r =
      -nHess (d.endG H r) (d.endN H r) i j x +
        d.endN H r x * (ricci (d.endG H r) x i j - 2 * kSquare (d.endG H r) (d.endK H r) i j x) := by
  let s : J := ⟨r,hJ hr⟩
  have hz : (s.val,x) ∈ J.carrier ×ˢ H.Φ.target := ⟨s.property,hx⟩
  have ha := d.product.adm d.space H.atlas hz d.vacuum i j
  rw [d.mean_zero,zero_mul,add_zero,hessian d H s hx] at ha
  have hs := square_matrix d H s hx i j
  have hR := Harmonic.metricMatrix_ricci (d.product.riemannian d.space s) H.atlas hx i j
  change derivWithin (fun v => d.endK H v x i j) (Ici 0) s.val =
    -nHess (d.endG H s.val) (d.endN H s.val) i j x + d.endN H s.val x *
      (ricci (metricMatrix H.Φ (d.product.metric s.val)) x i j -
        2 * kSquare (d.endG H s.val) (d.endK H s.val) i j x)
  rw [hR,← hs]
  exact deriv_right hJ hr ha

end EndEquations
end Curvature.Development
