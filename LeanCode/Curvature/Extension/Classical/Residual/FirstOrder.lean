import Curvature.Extension.Classical.Residual.Quadratic
import Curvature.Extension.Classical.Residual.Flat

/-!
# Enhanced estimates for differentiated products

The derivative is spatial. By the weak Leibniz rule its two terms
have types T × T and A × Z, respectively. Thus the enhanced bound
holds even though a general derivative from T takes values only in Z.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

namespace Curvature.Extension.Classical.Residual

attribute [local instance] inputSpace correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 550000

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

def FirstOrder (u : Input → T E) : Prop :=
  ∀ i, Quadratic (fun y => dT E i (u y))

namespace FirstOrder

variable {u v : Input → T E}

theorem derivative (hu : FirstOrder u) (i : Spatial) :
    Quadratic (fun y => dT E i (u y)) := hu i

theorem congr (hu : FirstOrder u) (he : ∀ y : Input, y.snd = 0 → u y = v y) :
    FirstOrder v := fun i =>
  (hu i).congr fun y hy => congrArg (dT E i) (he y hy)

theorem add (hu : FirstOrder u) (hv : FirstOrder v) : FirstOrder (fun y => u y + v y) :=
  fun i => ((hu i).add (hv i)).congr fun y _ => (map_add (dT E i) (u y) (v y)).symm

theorem smul (hu : FirstOrder u) (r : ℝ) : FirstOrder (fun y => r • u y) :=
  fun i => ((hu i).smul r).congr fun y _ => (map_smul (dT E i) r (u y)).symm

theorem map (hu : FirstOrder u) (L : E →L[ℝ] F) :
    FirstOrder (fun y => mapT L (u y)) :=
  fun i => ((hu i).map L).congr fun y _ => (dT_mapField L i (u y)).symm

theorem sum {ι : Type*} [Fintype ι] {w : ι → Input → T E}
    (h : ∀ i, FirstOrder (w i)) : FirstOrder (fun y => ∑ i, w i y) :=
  fun j => (Quadratic.sum (w := fun i y => dT E j (w i y)) (fun i => h i j)).congr
    fun y _ => (map_sum (dT E j) (fun i => w i y) Finset.univ).symm

theorem prodAT {u : Input → A E} {v : Input → T F}
    (hu : Regular τ u) (hv : Regular τ v) (B : E →L[ℝ] F →L[ℝ] G) :
    FirstOrder (fun y => mulAT B (u y) (v y)) := by
  intro i
  have ha := Quadratic.prodTT (hu.map (dA E i)) hv B
  have hb := Quadratic.prodAZ hu (hv.map (dT F i)) B
  exact (ha.add hb).congr fun y _ => (dT_mulAT B i (u y) (v y)).symm

end FirstOrder

theorem Matches.lift {u v : Input → Z ℝ} (h : Matches u v) (hu : Regular τ u)
    (hi : Spatial → Spatial → Input → A ℝ)
    (hh : ∀ i j, Regular τ (hi i j)) (i j : Spatial) :
    Matches (fun y => δ i j • u y + mulAZ scalarMul (hi i j y) (u y))
      (fun y => δ i j • v y) :=
  (h.smul (δ i j)).add_quad (Quadratic.prodAZ (hh i j) hu scalarMul)

end Curvature.Extension.Classical.Residual
