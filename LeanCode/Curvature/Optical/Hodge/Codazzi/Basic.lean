import Curvature.Optical.Hodge.Setting.Coordinates

/-!
# Weighted Codazzi one-forms

Lemma `st:hodge:codazzi`. The two expressions use the actual horizontal
covariant derivative, the transported time connection and the same
positive lapse. The frame is used only to carry out a contraction.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData
open Sharp (X)
open Sharp.Frame (Basis₂ SlabField)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {t : ℝ}

def torsionQ : SlabField 0 1 := fun z =>
  G.Dt G.zeta z + G.dot G.K G.zeta z + G.tr G.K z • G.kappaBar z

theorem torsionQ_apply (z : ℝ × X) (v : X) :
    oneFormEquiv X (G.torsionQ z) v =
      oneFormEquiv X (G.Dt G.zeta z) v + oneFormEquiv X (G.dot G.K G.zeta z) v +
        G.tr G.K z * oneFormEquiv X (G.kappaBar z) v := by
  simp only [torsionQ,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

def divergence (F : SlabField 0 2) (ht : t ∈ Icc 0 s) (y : X) (e : Basis₂) (v : X) :=
  ∑ i, bilinear (G.spatial F ht y (e i)) (e i) v

def weighted : SlabField 0 2 := fun z => G.n z • G.h z

def traceK (z : ℝ × X) := G.n z * G.τ z

end Curvature.Optical.Hodge.Geometry
