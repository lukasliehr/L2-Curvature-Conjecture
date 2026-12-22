import Curvature.Optical.Bootstrap.Scalar.Pair
import Curvature.Optical.Potential

/-!
# The scalar pair in a positive product chart

For step 3 of `st:fd112-2:scalar`, use the same oriented real pair
in the graph equation and the acceleration lemma. The curvature slot
on the two positive screen columns and the two null rays determines
twice the dual scalar. This also handles the two closed time faces.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Bootstrap.Scalar

open Sharp (X Cutoff slab)
open ClosedData
open NormalFoliation.OrientedVolume (timeFirst)
open Sobolev (L2Class Hs)
open Heat (Profiles)
open Heat.Parameter (Time)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 260000

private theorem dual_slot {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {P : Screen V} {e : Basis (Fin 2) ℝ P.plane} {o : Orientation ℝ V Slot}
    {F : Tensor V 0 4} (hp : P.Valid) (he : Observer.OrthoFrame P.gamma e)
    (hd : finrank ℝ V = 4) (ho : Bel.volume P.flat o ![P.T,P.N,(e 0).val,(e 1).val] = 1)
    (h : Bel.IsWeyl P.flat F) :
    Bel.value F (e 0).val (e 1).val (P.T-P.N) (P.T+P.N) =
      2 * Contraction.scalar P (Bel.leftDual P.flat o F) := by
  obtain ⟨b,hb,hT,hN,hx⟩ := Contraction.adapted hp he hd
  have hb' : b.orientation = o := ScreenAlgebra.orientation hb (by rw [hT,hN,hx,hx,ho])
  have hh := (ScreenAlgebra.identities h hb hb').dual 0 1
  rw [ScreenAlgebra.epsilon_eq hb hb',show Bel.Null.J 0 1 = 1 from rfl,mul_one] at hh
  simp only [Bel.Null.sigma,Bel.Null.rho,Bel.Null.incoming,Bel.Null.outgoing,hT,hN,hx] at hh
  exact hh

section Chart

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s Λ : ℝ} (G : Hodge.Setting s E M) {z : ℝ × X}
    {χ : OpenPartialHomeomorph M E} {H : BroadFace.Chart s Λ E M}

local notation "S" => 𝓘(ℝ,E)
local notation "U" => ClosedData.cylinder 0 s X
local notation "e" => G.e (Prod.fst z) (Prod.snd z)

private theorem rho_chart (hz : z ∈ U) (hχ : χ ∈ maximalAtlas S ∞ M) (hx : G.x z ∈ χ.source) :
    G.ρ z = G.d.rhoIn χ (G.P.ΦIn χ z) := by
  letI := tangent_finite S (G.Φ z).2
  have hh (ξ : OpenPartialHomeomorph M E) (hξ : ξ ∈ maximalAtlas S ∞ M)
      (hy : G.x z ∈ ξ.source) :
      1/4 * Bel.value (G.d.cutCurvature (G.Φ z)) (G.d.B (G.Φ z)) (G.d.L (G.Φ z))
        (G.d.B (G.Φ z)) (G.d.L (G.Φ z)) = G.d.rhoIn ξ (G.P.ΦIn ξ z) := by
    rw [G.d.cutCurvature_in_chart hξ (G.mem hz).1 hy,G.d.linear_B hξ (G.mem hz) hy,
      G.d.linear_L hξ (G.mem hz) hy]
    rfl
  exact (hh _ (chart_mem_maximalAtlas (I := S) (n := ∞) (G.x z))
    (mem_chart_source E (G.x z))).symm.trans (hh χ hχ hx)

private theorem sigma_cut (hz : z ∈ U) :
    letI := tangent_finite S (G.Φ z).2
    Bel.value (G.d.cutCurvature (G.Φ z)) (G.lift hz (e 0)).val (G.lift hz (e 1)).val
      (G.d.B (G.Φ z)) (G.d.L (G.Φ z)) = 2 * CutTrace.sigma G z := by
  letI := tangent_finite S (G.Φ z).2
  have hd : finrank ℝ (Tangent E (G.Φ z)) = 4 := by
    rw [finrank_prod,tangent_finrank (I := S),← finrank_prod]
    exact G.d.interior.dimension_four
  have hh := dual_slot (P := G.d.screen (G.Φ z) (G.mem hz)) (o := G.o.fibre (G.Φ z))
    (F := G.d.cutCurvature (G.Φ z)) («e» := (e).map (G.lift hz))
    (G.d.screen_valid (G.mem hz)) (G.lift_ortho hz (G.ortho hz)) hd
    (by rw [Basis.map_apply,Basis.map_apply]; exact G.oriented z hz)
    (G.d.cutCurvature_weyl (G.mem hz))
  rw [Basis.map_apply,Basis.map_apply] at hh
  rw [CutTrace.sigma,dif_pos hz]
  exact hh

private theorem sigma_chart (hz : z ∈ U) (hχ : χ ∈ maximalAtlas S ∞ M) (hx : G.x z ∈ χ.source) :
    let y := G.P.ΦIn χ z
    Bel.value (G.d.tensorIn χ y) (G.P.ZIn χ z (e 0)) (G.P.ZIn χ z (e 1))
      (G.d.BIn χ y) (G.d.LIn χ y) = 2 * CutTrace.sigma G z := by
  have h := sigma_cut G hz
  erw [G.d.cutCurvature_in_chart hχ (G.mem hz).1 hx,G.lift_coordinates hχ hz hx,
    G.lift_coordinates hχ hz hx,G.d.linear_B hχ (G.mem hz) hx,G.d.linear_L hχ (G.mem hz) hx] at h
  exact h

private theorem sigma_positive (f : Potential.Frame H) (hz : z ∈ U) (c : Potential.Coordinates H z) :
    let y := H.transport.ΦIn c.chart z
    Bel.value (H.d.tensorIn c.chart y) (H.columnIn f.e c.chart 0 z) (H.columnIn f.e c.chart 1 z)
      (H.d.BIn c.chart y) (H.d.LIn c.chart y) =
        2 * H.d.sigmaIn c.atlas (H.mem hz) c.mem (timeFirst H.o.basis).orientation := by
  let P := H.d.screenIn c.atlas (H.mem hz) c.mem
  let y := H.transport.ΦIn c.chart z
  have h := dual_slot (H.d.screenIn_valid c.atlas (H.mem hz) c.mem)
    (f.basisIn_ortho c.atlas hz c.mem) H.d.interior.dimension_four
    (f.basisIn_volume c.atlas hz c.mem c.positive) (H.d.tensorIn_vacuum c.atlas (H.mem hz) c.mem)
  have hl : P.T + P.N = H.d.LIn c.chart y := by simp [P,screenIn,TIn,LIn,y,Transported.ΦIn]
  have hb : P.T - P.N = H.d.BIn c.chart y := by simp [P,screenIn,TIn,BIn,y,Transported.ΦIn]
  dsimp only [P] at hl hb
  rw [Contraction.scalar,hl,hb,f.basisIn_apply,f.basisIn_apply] at h
  dsimp only [sigmaIn]
  exact h

end Chart

variable {C : Cutoff} {p : Profiles} {K₀ h η s B : ℝ} (A : SmallFace C p K₀ h η s)
    {z : PlaneEvent}

theorem scalarDatum_chart (hz : z ∈ Planar.strip s) :
    GraphPair.scalarDatum A z = Potential.curvature A.broad.toChart z := by
  let H := A.broad.toChart
  let c := Potential.coordinates H hz
  have hr := rho_chart A.setting hz c.atlas c.mem
  have hs : CutTrace.sigma A.setting z =
      H.d.sigmaIn c.atlas (H.mem hz) c.mem (timeFirst H.o.basis).orientation := by
    apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    exact (sigma_chart A.setting hz c.atlas c.mem).symm.trans
      (sigma_positive (Potential.parallelFrame A.broad) hz c)
  rw [Potential.curvature_eq H hz,Potential.curvatureAt,GraphPair.scalarDatum,hr,hs]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp only [PiLp.smul_apply,
     smul_eq_mul] <;> rfl

theorem scalarDatum_ae :
    GraphPair.scalarDatum A =ᵐ[slab s] Potential.curvature A.broad.toChart :=
  (RaySup.mem_strip s).mono fun _ hz => scalarDatum_chart A hz

theorem potential_data {A : SmallFace C p K₀ h η s}
    {W : Time s → Hs.realSpace 1 2 X} {D : Time s → L2Class 2 X}
    {w₀ : Hs.realSpace (1/2) 2 X} {E : Time s → Hs.realSpace (1/2) 2 X}
    {w d e : PlaneEvent → X} (H : GraphPair.Solution A B W D w₀ E w d e) :
    Potential.Data s w d e (Potential.curvature A.broad.toChart) := by
  refine ⟨H.weak.source,H.weak.derivative,H.weak.error,H.weak.weak,
    H.weak.equation.congr EventuallyEq.rfl ?_⟩
  have he := scalarDatum_ae A
  rw [Sharp.slab_open] at he
  exact he

end Curvature.Optical.Bootstrap.Scalar
