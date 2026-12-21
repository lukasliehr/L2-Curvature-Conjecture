import Curvature.Calculus.ClosedFlow.Extensions
import Curvature.Calculus.ClosedFlow.Parameter

/-!
# Smooth ODEs on a compact time interval

`st:fm094-1:closed-flow` (part10.tex, lines 2248–2324).
`smooth_of_extensions` converts continuous interior jets to smoothness
on closed time slabs in parameter charts. `parameter_flow` gives joint
regularity on the full relatively open domain and
`parameter_integral_jets` differentiates the equation in those charts.
The value on a singleton is the initial position.
-/

open Filter Set
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Calculus.ClosedFlow
open Optical Parabolic

variable {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace P] [ChartedSpace H P]
    {a b s r : ℝ} {O : Set E} {V : ℝ × E × P → E} {x : E}

theorem singleton_maximal (a : ℝ) (V : ℝ × E → E) (hx : x ∈ O) :
    MaximalSolution (Icc a a ×ˢ O) V a x (Icc a a) (fun _ => x) := by
  rw [Icc_self]
  refine ⟨⟨singleton_nonempty _,ordConnected_singleton,continuousOn_const,
    fun _ ht => ⟨ht,hx⟩,fun h => False.elim (not_nontrivial_singleton h)⟩,
    ⟨mem_singleton _,rfl⟩,?_⟩
  intro I z hz _ he
  refine ⟨fun _ ht => (hz.graph _ ht).1,fun t ht => ?_⟩
  rw [show t = a from (hz.graph _ ht).1]
  exact he.symm

theorem singleton_smooth :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, H))) 𝓘(ℝ, E) ∞
      (fun z : ℝ × E × P => z.2.1) :=
  (show ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, H)))
    (𝓘(ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, H))) ∞ (id : ℝ × E × P → ℝ × E × P)
    from contMDiff_id).snd.fst

theorem singleton_integral (a : ℝ) (W : ℝ × E × H → E) (j : ℕ) (x : E × H) :
    x.1 - x.1 = (∫ t in a..a, W (t,x)) ∧
    iteratedFDeriv ℝ j (fun y : E × H => y.1 - y.1) x =
      ∫ t in a..a, spatialJet j W (t,x) := by simp

variable [FiniteDimensional ℝ E] (hab : a < b) (ho : IsOpen O) (hv : Regular H a b O V)
include hab ho hv

theorem parameter_maximal (hs : s ∈ Icc a b) (hx : x ∈ O) (p : P) :
    MaximalSolution (Icc a b ×ˢ O) (parameterField V p) s x
      (times a b O (parameterField V p) s x)
      (fun t => paramEval a b O V s (t,x,p)) :=
  maximal hab ho (hv.fixed p) hs hx

theorem parameter_continue {z : ℝ → E} {I : Set ℝ} {K : Set E} {p : P}
    (hz : Solution (Icc a b ×ˢ O) (parameterField V p) I z) (hs : s ∈ I) (he : z s = x)
    (hr : r ∈ closure I) (hr' : r ∈ Icc a b) (hk : IsCompact K) (hK : K ⊆ O)
    (hb : MapsTo z I K) : (r,x,p) ∈ paramDomain a b O V s :=
  continue_to hab ho (hv.fixed p) hz hs he hr hr' hk hK hb

end Curvature.Calculus.ClosedFlow
