import Curvature.Coulomb.Buffer.Transport
import Curvature.Terminal.BufferWindow
import Curvature.Terminal.FermiWindow.Framed

/-!
# A normalized Fermi interval from a bound on its initial connection

Lemma `st:fd198-2:fermi-window`. Take a coefficient record on `[s,u]` and a smooth orthonormal
spatial frame at s with bounded columns and `D_x F^s ∈ H^q(dx)` for all q. Let N bound its external
rotational norm and put `C = 20(1+C_S)(1+H)³`. If `(N + C(u-s)) exp(C(u-s)) ≤ γ₀(C_S,K)`, the Fermi
transport F of the frame gives a normal Coulomb window with the slice constants of the record, and F
with its normalized logarithm `φ(t) = Φ(g(t),F(t))` is a framed interval of a smooth adapted Coulomb
frame. The rotational norm of F is at most `(N + C(u-s)) exp(C(u-s))` on `[s,u]`. If the initial
rotational divergence vanishes, then `φ(s) = 0`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal

open Bel (ChartPoint)
open Coulomb (Frame Mat₃ cov divergence_trace_iff frameArray normH1 rotational rotational_smooth
  traceForm windowThreshold)
open Coulomb.Buffer (fermi_transport transportCost transportCost_nonneg)
open Coulomb.BufferData (IsFermi)
open Coulomb.Window (SobolevPath)
open FermiWindow (angle framed rotated)
open Harmonic (X)
open Optical.NormalData (Event)
open Sobolev (Gradient classicalGradient)
open Temporal (Leaf)

local notation "S₃" => 𝓘(ℝ,X)

universe v

variable {D : MaximalData.{v}} {Λ₀ : ℝ} {C : InitialCoordinates D Λ₀} {E L M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace L]
    [TopologicalSpace M] [ChartedSpace L M] {I : ModelWithCorners ℝ E L} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)]
    {d : Development D I J h t ι F} {s u : ℝ} {c : WindowConstants}

namespace CoefficientWindow

variable (R : CoefficientWindow C d s u c)

/-- The rotational `H¹` norm `‖Γ‖₂ + ‖∇Γ‖₂` of a spatial frame of the leaf at the time r, where
`Γ_{ab}(Y) = g(∇_Y G_b,G_a)`, for the metric and the volume of the record. -/
def rotationalNorm (r : Time.Domain.closedInterval R.lt) (G : Fin 3 → X → X) : ℝ :=
  let hg := Coulomb.Leaf.riemannian R.slab r
  let Γ := rotational hg.toSmoothMetric G
  normH1 hg Γ (cov hg.toSmoothMetric Γ)

variable {R}

/-- The norm of the connection of the window is the rotational norm of its frame. -/
theorem frameWindow_norm {G : Fin 3 → Event → X} (hG : R.IsSpatialFrame G) {r : ℝ}
    (hr : r ∈ Icc s u) : (R.frameWindow hG).connectionNorm hr =
      R.rotationalNorm ⟨r,hr⟩ fun i y => G i (r,y) := by
  rw [Coulomb.WindowData.connectionNorm,Coulomb.FrameFamily.connection_eq _ hr]
  rfl

/-- The Fermi transport of a frame on the leaf at s satisfies the hypotheses of the second part of
the buffer-data lemma. -/
theorem fermi_spatial {E₀ : Fin 3 → X → X} {G : Fin 3 → Event → X}
    (hG : IsFermi R.buffer E₀ G)
    (hf : ∀ r (hr : r ∈ Icc s u), Frame (Coulomb.Leaf.metric R.slab ⟨r,hr⟩) fun i y => G i (r,y))
    (hp : ∀ q, SobolevPath s u ⊤ q fun r => Coulomb.slotArray (Coulomb.Leaf.rotation R.slab G r)) :
    R.IsSpatialFrame G where
  smooth j := (Coulomb.familySmooth_iff_contDiffOn R.lt.le).mp (hG.smooth j)
  orthonormal r hr := (hf r hr).orthonormal
  path q := (SobolevPath.pi fun j : Fin 3 => (hp q).entry fun _ => j).congr fun r _ =>
    funext fun y => PiLp.ext fun j => Coulomb.components_axis (Coulomb.Leaf.rotation R.slab G r) y j

variable (R)

/-- **Lemma** `st:fd198-2:fermi-window`. The Fermi transport G of the frame `E₀` on the leaf at s
and its normalized logarithm give a framed interval on `[s,u]` with a smooth adapted Coulomb
frame. Here N bounds the rotational norm of `E₀` and the hypothesis is
`(N + C(u-s)) exp(C(u-s)) ≤ γ₀(C_S,K)` for `C = 20(1+C_S)(1+H)³`. -/
theorem fermi_window {E₀ : Fin 3 → X → X} (h₀ : Frame (LowReference.chartMetric d C.x s) E₀)
    (hb : ∃ B, ∀ y, ‖frameArray fun i => E₀ i y‖ ≤ B)
    (hD : ∀ q, ∃ v : Connection.Buffer.H q (Gradient 3 Mat₃), Connection.Buffer.H.value q v
      =ᵐ[volume] classicalGradient fun y => frameArray fun i => E₀ i y)
    {N : ℝ} (hN : R.rotationalNorm ⟨s,left_mem_Icc.mpr R.lt.le⟩ E₀ ≤ N)
    (hγ : (N + transportCost c.C_S c.H * (u - s)) * Real.exp (transportCost c.C_S c.H * (u - s)) ≤
      windowThreshold c.C_S c.K) :
    ∃ (G : Fin 3 → Event → X) (hG : R.IsSpatialFrame G),
      let W := R.frameWindow hG
      (IsFermi R.buffer E₀ G ∧ ∀ G', IsFermi R.buffer E₀ G' →
        ∀ i, ∀ r ∈ Icc s u, ∀ y, G' i (r,y) = G i (r,y)) ∧
      (∃ w : FramedWindow R.slab (rotated W) s u, w.F = G ∧
        ∀ r y, w.φ (r,y) = (W.leafLogarithm r).representative y) ∧
      ((∀ j, Optical.Slab.Smooth (Icc s u) (rotated W j)) ∧ ∀ z ∈ R.slab.slab,
        ∃ b : Basis (Fin 4) ℝ ChartPoint, b 0 = R.slab.T z ∧
          (∀ j : Fin 3, b j.succ = (0,rotated W j z)) ∧
          Observer.LorentzFrame (R.slab.metric z).toBilinForm b 0) ∧
      (∀ r (hr : r ∈ Icc s u), R.rotationalNorm ⟨r,hr⟩ (fun i y => G i (r,y)) ≤
        (N + transportCost c.C_S c.H * (u - s)) *
          Real.exp (transportCost c.C_S c.H * (u - s))) ∧
      let hg := Coulomb.Leaf.riemannian R.slab ⟨s,left_mem_Icc.mpr R.lt.le⟩
      (∀ y, traceForm hg (cov hg.toSmoothMetric (rotational hg.toSmoothMetric E₀)) y = 0) →
        W.leafLogarithm s = 0 ∧ ∀ y, angle W (s,y) = 0 := by
  have hs : s ∈ Icc s u := left_mem_Icc.mpr R.lt.le
  obtain ⟨G,⟨hF,hu⟩,hf,hp,-,-,hn⟩ := fermi_transport R.buffer h₀ hb hD
  have hG : R.IsSpatialFrame G := fermi_spatial hF hf fun q => (hp q).2.2
  have hC := transportCost_nonneg c.one_le_S c.nonneg
  have hE : (fun i y => G i (s,y)) = E₀ := funext fun i => funext (hF.initial i)
  have hr (r : ℝ) (hr : r ∈ Icc s u) : R.rotationalNorm ⟨r,hr⟩ (fun i y => G i (r,y)) =
      Coulomb.Buffer.connectionNorm R.buffer G r := by
    rw [Coulomb.Buffer.connectionNorm,dif_pos hr]
    rfl
  have h₁ (r : ℝ) (h : r ∈ Icc s u) : R.rotationalNorm ⟨r,h⟩ (fun i y => G i (r,y)) ≤
      (N + transportCost c.C_S c.H * (u - s)) *
        Real.exp (transportCost c.C_S c.H * (u - s)) := by
    have h₂ : Coulomb.Buffer.connectionNorm R.buffer G s ≤ N := by
      rw [← hr s hs,hE]
      exact hN
    have h₃ : transportCost c.C_S c.H * (r - s) ≤ transportCost c.C_S c.H * (u - s) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right h.2 s) hC
    have h₄ : 0 ≤ Coulomb.Buffer.connectionNorm R.buffer G s := by
      rw [← hr s hs]
      exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [hr r h]
    refine (hn r h).2.trans (mul_le_mul (add_le_add h₂ h₃) (Real.exp_le_exp.mpr h₃)
      (Real.exp_pos _).le (add_nonneg (h₄.trans h₂) (mul_nonneg hC (sub_nonneg.mpr R.lt.le))))
  have hW (r : ℝ) (h : r ∈ Icc s u) := (frameWindow_norm hG h).trans_le (h₁ r h)
  let w : FramedWindow R.slab (rotated (R.frameWindow hG)) s u :=
    framed (D := R.frameWindow hG) R.lt hγ hW (hF.fermi R.lt) fun q => (hp q).2.1
  refine ⟨G,hG,⟨hF,hu⟩,⟨w,rfl,fun _ _ => rfl⟩,⟨FrameCover.rotated_smooth w.rotated,fun z hz =>
    FrameCover.exists_adapted (R.slab.n_pos hz) (FrameCover.rotated_orthonormal w.rotated rfl hz)⟩,
    h₁,fun ht => ?_⟩
  have h₅ : (R.frameWindow hG).leafLogarithm s = 0 := by
    refine (R.frameWindow hG).leafLogarithm_zero hs ((hW s hs).trans
      (hγ.trans Coulomb.windowThreshold_le)) ?_
    rw [Coulomb.FrameFamily.connection_eq _ hs]
    have hg := Coulomb.Leaf.riemannian R.slab ⟨s,hs⟩
    have h₆ := (divergence_trace_iff hg (rotational_smooth hg h₀)).mpr ht
    rw [← hE] at h₆
    exact h₆
  refine ⟨h₅,fun y => ?_⟩
  have h₇ : (0 : Coulomb.SkewX).representative y = 0 :=
    DFunLike.congr_fun (map_zero (Elliptic.X.representativeL ℝ Coulomb.Skew₃)) y
  rw [angle,h₅]
  exact congrArg Subtype.val h₇

end CoefficientWindow
end Curvature.Terminal
