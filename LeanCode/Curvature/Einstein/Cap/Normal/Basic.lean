import Curvature.Einstein.Cap.Basic
import Curvature.Einstein.CanonicalWave.Slice
import Curvature.Einstein.Reduced

/-!
# The first jet in normal coordinates at a cap

For `st:einstein-b:cap-matching:same-side`, both charts use the same
spatial labels, negative time on the given side and time direction
`-ε T`. The time derivative of the spatial block uses both orders of
the second form. No symmetry assumption on that form is needed here.
-/

open Filter Module Set IsManifold Manifold
open scoped Matrix.Norms.L2Operator ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.Cap

open Sobolev (axis)

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)

variable {N M P : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    [TopologicalSpace P] [ChartedSpace Half P] [IsManifold R ∞ P] {ε : ℝ}

def labelVector (p : N) (y : Space) (i : Fin 3) : TangentSpace S (label p y) :=
  mfderiv S S (label p) y (axis i)

def component (L : BilinearField S N) (p : N) (x : X) (i j : Fin 3) : ℝ :=
  L (label p (spacePart x)) (labelVector p (spacePart x) i) (labelVector p (spacePart x) j)

/-- An open extension of a normal chart on a past half-neighbourhood.
The original metric only enters the pullback on that half. -/
structure Normal (A : Face N M ε) (p : N) where
  Z : OpenPartialHomeomorph X X
  G : X → Sym 4
  zero : 0 ∈ Z.source
  center : Z 0 = extChartAt R (A.j p) (A.j p)
  smooth : ContDiffOn ℝ ∞ Z Z.source
  inverse : ContDiffOn ℝ ∞ Z.symm Z.target
  side : ∀ x ∈ Z.source, 0 ≤ Z x 0 ↔ x 0 ≤ 0
  strict : ∀ x ∈ Z.source, 0 < Z x 0 ↔ x 0 < 0
  target : ∀ x ∈ Z.source, x 0 ≤ 0 → Z x ∈ (extChartAt R (A.j p)).target
  labels : ∀ x ∈ Z.source, spacePart x ∈ D p
  label_source : ∀ x ∈ Z.source, A.j (label p (spacePart x)) ∈ (extChartAt R (A.j p)).source
  face : ∀ x ∈ Z.source, x 0 = 0 →
    Z x = extChartAt R (A.j p) (A.j (label p (spacePart x)))
  normal : ∀ x ∈ Z.source, x 0 = 0 →
    fderiv ℝ Z x (axis 0) = -ε • chartD R (A.j p) (A.j (label p (spacePart x)))
      (A.T (label p (spacePart x)))
  pull : ∀ x ∈ Z.source, x 0 ≤ 0 → ∀ u v,
    metric G x u v = chartMetric R A.g (A.j p) (Z x) (fderiv ℝ Z x u) (fderiv ℝ Z x v)
  G_smooth : ContDiffOn ℝ ∞ G Z.source
  regular : MapsTo G Z.source Einstein.regular
  vacuum : ∀ x ∈ Z.source, x 0 < 0 → Chart.ricci (metric G) x = 0
  time : ∀ x ∈ Z.source, x 0 = 0 → (G x).val 0 0 = -1
  cross : ∀ x ∈ Z.source, x 0 = 0 → ∀ i : Fin 3, (G x).val 0 i.succ = 0
  space : ∀ x ∈ Z.source, x 0 = 0 → (spatial (G x).val).PosDef
  tangential : ∀ x ∈ Z.source, x 0 = 0 → ∀ i j : Fin 3,
    (G x).val i.succ j.succ = component A.h p x i j
  dt_time : ∀ x ∈ Z.source, x 0 = 0 → (jet G x 0).val 0 0 = 0
  dt_cross : ∀ x ∈ Z.source, x 0 = 0 → ∀ i : Fin 3, (jet G x 0).val 0 i.succ = 0
  dt_space : ∀ x ∈ Z.source, x 0 = 0 → ∀ i j : Fin 3,
    (jet G x 0).val i.succ j.succ = ε * (component A.k p x i j + component A.k p x j i)

variable {A : Face N M ε} {B : Face N P ε} {p : N} {x : X}

theorem Compatible.value (h : Compatible A B) (a : Normal A p) (b : Normal B p)
    (ha : x ∈ a.Z.source) (hb : x ∈ b.Z.source) (hx : x 0 = 0) :
    a.G x = b.G x := by
  apply Subtype.ext
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · rw [a.time x ha hx,b.time x hb hx]
  · rw [a.cross x ha hx,b.cross x hb hx]
  · rw [(symm (a.G x)).apply,(symm (b.G x)).apply,a.cross x ha hx,b.cross x hb hx]
  · rw [a.tangential x ha hx,b.tangential x hb hx,h.metric]

theorem Compatible.firstJet (h : Compatible A B) (a : Normal A p) (b : Normal B p)
    (ha : x ∈ a.Z.source) (hb : x ∈ b.Z.source) (hx : x 0 = 0) :
    a.G x = b.G x ∧ jet a.G x = jet b.G x := by
  refine ⟨h.value a b ha hb hx,?_⟩
  funext k
  cases k using Fin.cases with
  | zero =>
    apply Subtype.ext
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · rw [a.dt_time x ha hx,b.dt_time x hb hx]
    · rw [a.dt_cross x ha hx,b.dt_cross x hb hx]
    · rw [(symm (jet a.G x 0)).apply,(symm (jet b.G x 0)).apply,
        a.dt_cross x ha hx,b.dt_cross x hb hx]
    · rw [a.dt_space x ha hx,b.dt_space x hb hx,h.second]
  | succ k =>
    let L := CanonicalData.sliceIn
    have hl : L (spacePart x) = x := by
      change point 0 (spacePart x) = x
      rw [← hx,point_spacePart]
    have he : a.G ∘ L =ᶠ[𝓝 (spacePart x)] b.G ∘ L := by
      filter_upwards [L.continuous.continuousAt.preimage_mem_nhds
        ((a.Z.open_source.inter b.Z.open_source).mem_nhds
          (show L (spacePart x) ∈ a.Z.source ∩ b.Z.source by rw [hl]; exact ⟨ha,hb⟩))] with y hy
      exact h.value a b hy.1 hy.2 rfl
    have hd := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ ((a.G_smooth.contDiffAt
        (a.Z.open_source.mem_nhds (hl.symm ▸ ha))).differentiableAt (by simp))
        L.differentiableAt,
      fderiv_comp _ ((b.G_smooth.contDiffAt
        (b.Z.open_source.mem_nhds (hl.symm ▸ hb))).differentiableAt (by simp))
        L.differentiableAt,L.fderiv,hl] at hd
    simpa only [ContinuousLinearMap.comp_apply,CanonicalData.sliceIn_axis,L,jet] using
      DFunLike.congr_fun hd (axis k)

end Curvature.Einstein.Cap
