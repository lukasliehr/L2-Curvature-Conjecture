import Curvature.WaveAtlas.JetBounds.Embedding
import Curvature.WaveAtlas.Collar.Norms
import Curvature.Einstein.Filled.Packet

/-!
# The full array of ordered metric entries

Theorem `st:a15-collar:wave` (3). Evaluation of each matrix entry
commutes with the ordered letters throughout the ambient smooth
domain. The full array has the same Euclidean length as the array
of derivatives in the embedded symmetric space.
-/

open Filter MeasureTheory Metric Module Set Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas.JetBounds

open Harmonic (X)
open Sobolev (axis directional)
open Einstein (point Sym entryEquiv)
open Einstein.Filled.Ordered (Word word_smooth)
open Einstein.Iteration (openSlab isOpen_openSlab point_mem_openSlab)

def entries (p : ℕ) (G : Einstein.X → Sym 4) (z : Einstein.X) : Ordered p :=
  WithLp.toLp 2 fun a => directional (List.ofFn (axis ∘ a.1))
    (fun u => (G u).val a.2.1 a.2.2) z

variable {G H : Einstein.X → Sym 4} {U : Set Einstein.X} {z : Einstein.X}
    {a t : ℝ} {x : X}

theorem entries_congr (p : ℕ) (he : G =ᶠ[𝓝 z] H) : entries p G z = entries p H z := by
  ext a
  exact (Sobolev.directional_congr
    (he.mono fun _ h => congrArg (fun A : Sym 4 => A.val a.2.1 a.2.2) h)
    (List.ofFn (axis ∘ a.1))).eq_of_nhds

theorem ordered_eq {c : CollarParameters} {D : MaximalData}
    {d : NormalFoliation.Data (E := X) c.interval D.M}
    {ψ : OpenPartialHomeomorph D.M X} {V : Set D.M} (χ : WaveMap d ψ V)
    (he : EqOn χ.G G χ.target) (p : ℕ) (hz : z ∈ χ.target) :
    χ.ordered p z = entries p G z :=
  entries_congr p (eventually_of_mem (χ.target_open.mem_nhds hz) he)

theorem entry_word (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ G U)
    (l : List (Fin 4)) (i j : Fin 4) (hz : z ∈ U) :
    directional (l.map axis) (fun u => (G u).val i j) z =
      (directional (l.map axis) G z).val i j := by
  induction l generalizing z with
  | nil => rfl
  | cons k l ih =>
    let L := (Einstein.entry 4 i j).comp
      (selfAdjoint.submodule ℝ (Einstein.Mat 4)).subtypeL
    let f := directional (l.map axis) G
    have hd : DifferentiableAt ℝ f z :=
      ((word_smooth ho hg l).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    have he : directional (l.map axis) (fun u => (G u).val i j) =ᶠ[𝓝 z] L ∘ f :=
      (ho.eventually_mem hz).mono fun _ hy => ih hy
    change fderiv ℝ (directional (l.map axis) (fun u => (G u).val i j)) z (axis k) =
      L (fderiv ℝ f z (axis k))
    rw [he.fderiv_eq,(L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
    rfl

theorem norm_entries (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ G U) (p : ℕ)
    (hx : point t x ∈ U) :
    ‖entries p G (point t x)‖ = ‖Einstein.Filled.Ordered.array p G t x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_prod_type]
  change _ = ‖entryEquiv 4 (directional ((List.ofFn w).map axis) G (point t x))‖^2
  rw [Einstein.norm_entryEquiv,Einstein.entryNorm_sq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [entries,WithLp.ofLp_toLp,← List.map_ofFn,entry_word ho hg _ _ _ hx]

theorem continuous (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ G U)
    (hU : ∀ x, point t x ∈ U) (p : ℕ) : Continuous (Einstein.Filled.Ordered.array p G t) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Word p => Einstein.Reduction.E)).comp
  apply continuous_pi
  intro w
  exact (entryEquiv 4).continuous.comp
    (Einstein.EndWaves.Transfer.slice_smooth ho (word_smooth ho hg (List.ofFn w)) hU).continuous

theorem slab_bound (ha : 0 < a) (hg : ContDiffOn ℝ ∞ G (openSlab (2*a))) {p : ℕ} {D : ℝ}
    (h : Einstein.Filled.Ordered.RealBound p 2 (by norm_num) (Icc (-a) a) G D)
    (ht : t ∈ Icc (-a) a) (x : X) : ‖entries p G (point t x)‖ ≤ factor * D := by
  have hm (x : X) : point t x ∈ openSlab (2*a) :=
    point_mem_openSlab ⟨by linarith [ht.1],by linarith [ht.2]⟩ x
  rw [norm_entries (isOpen_openSlab _) hg p (hm x)]
  exact pointwise h ht x (continuous (isOpen_openSlab _) hg hm p)

end Curvature.WaveAtlas.JetBounds
