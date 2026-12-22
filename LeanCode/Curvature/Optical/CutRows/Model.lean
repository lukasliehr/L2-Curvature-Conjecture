import Curvature.Optical.CutRows.Normals
import Curvature.Optical.CutSlots.Contractions

/-!
# A common cut calculation for interior points and caps

The chart identities used below are consequences of the original
open or closed data. Only the time of the distinguished cut enters
the unit-length assertion. No field equation is required on the
other side of the slab.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutRows

open Chart CutAmbient CutLevel NormalFoliation
open Tensor (oneFormEquiv)

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddCommGroup V] [Module ℝ V]

local notation "Z" => ℝ × E
attribute [local instance] CutLevel.finite

def one (f : E → Lin E ℝ) (x : E) : E [×1]→L[ℝ] ℝ :=
  (continuousMultilinearCurryFin1 ℝ E ℝ).symm (f x)

def two (H : E → Form E) (x : E) : E [×2]→L[ℝ] ℝ := covTwo (E := E) (H x)

omit [FiniteDimensional ℝ E] in
theorem one_smooth {f : E → Lin E ℝ} {O : Set E} (hf : ContDiffOn ℝ ∞ f O) :
    ContDiffOn ℝ ∞ (one f) O :=
  (continuousMultilinearCurryFin1 ℝ E ℝ).symm.contDiff.comp_contDiffOn hf

omit [FiniteDimensional ℝ E] in
theorem two_smooth {H : E → Form E} {O : Set E} (hh : ContDiffOn ℝ ∞ H O) :
    ContDiffOn ℝ ∞ (two H) O :=
  (covTwo (E := E)).contDiff.comp_contDiffOn hh

structure Fields (C : CutLevel E M) (v : ℝ) where
  χ : C.CovField v 2
  χBar : C.CovField v 2
  κ : C.CovField v 1
  ζ : C.CovField v 1

variable {C : CutLevel E M} {t v : ℝ} {Q : Box E} {A : C.ChartAt}
    {p : C.level v} {s : Screen V} {L : C.Lift p s}

abbrev atCut (t : ℝ) (A : C.ChartAt) (p : C.level v) := (t,A.chart p.val)

/-- Identification of the normal derivatives and the curvature in the
smooth ambient box, on the lifted tangent slots. -/
structure Model [FiniteDimensional ℝ V] (R : C.Realization t A Q L)
    (F : Tensor V 0 4) (f : Fields C v) : Prop where
  unit : Q.UnitAt t
  time : R.linear s.T = Q.T (atCut t A p)
  space : R.linear s.N = NormalFoliation.space (Q.V (atCut t A p))
  curvature : ∀ u w x y, Bel.value F u w x y =
    curvatureValue Q.g (atCut t A p) (R.linear u) (R.linear w) (R.linear x) (R.linear y)
  outgoing : C.TensorExtends t A p f.χ (two (Q.second Q.L))
  incoming : C.TensorExtends t A p f.χBar (two (Q.second Q.B))
  torsion : C.TensorExtends t A p f.κ (one Q.torsion)
  corrected : C.TensorExtends t A p f.ζ (one (Q.torsion + Q.logD))

variable (R : C.Realization t A Q L)

include R in
theorem mem_box : atCut t A p ∈ Q.W := by
  exact ⟨R.patch.time,R.mem⟩

theorem push_pair (x y : C.tangent p) :
    Q.g (atCut t A p) (R.push x) (R.push y) = C.γ v p x y :=
  (R.metric (L.e x).val (L.e y).val).symm.trans (L.metric x y)

theorem vector_horizontal (x : C.tangent p) : R.push x = space (R.push x).2 :=
  by rw [Realization.push,R.lift]; rfl

theorem fixed_symmetric (x y : C.tangent p) :
    C.connection (R.fixed x) (R.fixed y) p = C.connection (R.fixed y) (R.fixed x) p := by
  apply L.e.injective
  apply Subtype.ext
  apply R.linear.injective
  change R.push _ = R.push _
  rw [R.fixed_cov,R.fixed_cov,Q.block.ambient.christoffel_symm (mem_box R)]

theorem pair_projection (w : Z) (x : C.tangent p) :
    Q.g (atCut t A p) (R.π w) (R.push x) = Q.g (atCut t A p) w (R.push x) := by
  rw [← show C.vertical (R.frame x) = R.push x from R.vertical_eq x]
  exact R.π_pair _ _

theorem pair_fixed (x y : C.tangent p) (w : Z) :
    Q.g (atCut t A p) (R.push (C.connection (R.fixed x) (R.fixed y) p)) w =
      Q.g (atCut t A p) (R.π (christoffel Q.g (atCut t A p) (R.push x) (R.push y))) w := by
  rw [R.fixed_cov]

theorem one_value {G : (ℝ × E) → Lin (ℝ × E) ℝ} {k : C.CovField v 1}
    (hk : C.TensorExtends t A p k (one G)) (x : C.tangent p) :
    oneFormEquiv _ (k p) x = G (atCut t A p) (R.push x) := by
  rw [← value_one _ (fun _ => x),R.tensor_value hk]
  rfl

theorem two_value {G : (ℝ × E) → Form (ℝ × E)} {k : C.CovField v 2}
    (hk : C.TensorExtends t A p k (two G)) (x y : C.tangent p) :
    bilinear (k p) x y = G (atCut t A p) (R.push x) (R.push y) := by
  rw [bilinear_apply,R.tensor_value hk]
  rfl

end Curvature.Optical.CutRows
