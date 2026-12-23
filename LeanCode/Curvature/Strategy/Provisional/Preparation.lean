import Curvature.Initial.SelectedInverse
import Curvature.Initial.StripInputs
import Curvature.Optical.InitialCap.Preparation
import Curvature.Strategy.Provisional.Partitions

/-!
# Common cap preparation

Definition 152.1, `st:fd152-1:cap-preparation`. One record keeps the strip preparation of the cap
seed, the finite tensor collection, the horizontal bases and the choices of the selected Cauchy
inverse. The selected parameters are built from the seed, so that the buffer constants, the heat
profile and the gluing cutoff agree by definition. The annulus witnesses are the ones in `p`.
-/

open Set
open scoped ContDiff Manifold Matrix RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Strategy.Provisional

open Initial
open Angular (Sphere)
open Annulus (CutoffInput Parameters)
open Parabolic.Graph (Ambient)
open ForcedStrip (Types)
open Optical.NormalData (minus)

set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- All choices made before the cap input. -/
structure Preparation (p : Parameters A) where
  seed : Optical.PreparedInitial.Seed.Choices p
  types : Types
  basis : StripSelection.Frame
  spectral : Heat.Bands.Cutoff
  frames : ScalarAssembly.Frames
  partitions : ScalarAssembly.Partitions
  β : ℝ
  range : β ∈ Ioo (0:ℝ) (1/2)
  frequency : FrequencyCutoff

/-- Every choice of the cap seed extends to a common preparation, for any tensor collection. -/
theorem exists_preparation (Q : Optical.PreparedInitial.Seed.Choices p) (R : Types)
    (B : StripSelection.Frame) : ∃ P : Preparation p, P.seed = Q ∧ P.types = R ∧ P.basis = B := by
  obtain ⟨N⟩ := exists_partitions
  exact ⟨⟨Q,R,B,Heat.Bands.Cutoff.standard,ScalarAssembly.frames,N,1/4,by norm_num,
    FrequencyCutoff.standard⟩,rfl,rfl,rfl⟩

namespace Preparation
variable (P : Preparation p)

/-- The selected parameters with the buffer constants, profile and gluing cutoff of the seed. -/
def parameters : SelectedParameters p where
  choices := P.seed.buffer
  spectral := P.spectral
  spatial := P.seed.spatial
  frames := P.frames
  partitions := P.partitions
  β := P.β
  range := P.range
  frequency := P.frequency

theorem parameters_eq : P.parameters.choices.C₀ = P.seed.strip.Cp ∧
    P.parameters.choices.D = P.seed.strip.D₀ ∧ P.parameters.choices.CL = P.seed.strip.CL ∧
    P.parameters.choices.εL = P.seed.strip.εL ∧
    P.parameters.choices.dyadic = P.seed.strip.dyadic ∧
    P.parameters.spatial = P.seed.spatial ∧ P.parameters.frames = P.frames ∧
    P.parameters.partitions = P.partitions := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The graph threshold `ε_g`. -/
abbrev threshold : ℝ := P.seed.threshold

/-- The joint extension witnesses, the constant `C_p`, one strip improvement witness and `ε_g`. -/
theorem choices :
    (1 ≤ p.W.C ∧ (∀ j, 0 < p.W.Cm j) ∧ (∀ j, 2 ≤ j → 0 < p.W.T j) ∧
      ∀ D : CutoffInput p, Annulus.Guarantees A D.d D.w p.W.C p.W.Cm p.W.T) ∧
    (1 ≤ P.seed.strip.Cdata ∧ √2 * P.seed.strip.Cdata ≤ P.seed.strip.Cp ∧
      ∀ D : CutoffInput p,
        Annulus.Defects.Conclusion D P.seed.strip.Cdata P.seed.strip.T) ∧
    Improvement.Witness p P.seed.strip.Cp P.seed.strip.D₀ P.seed.strip.CL P.seed.strip.CG
      P.seed.strip.εL ∧
    P.threshold = min P.seed.strip.εL
      (min 1 (Parabolic.Continuation.Threshold.ε / (3*P.seed.strip.Cp))) ∧ 0 < P.threshold := by
  obtain ⟨ha,hb,-,-,-,hc,hd⟩ := Optical.InitialCap.preparation_choices P.seed
  exact ⟨⟨p.W.ge_one,p.W.annular_pos,p.W.tame_pos,fun D => D.bounds⟩,ha,hb,hc,hd⟩

/-- The heat profile of the strip has order `64`, the spectral cutoff of the seed is the standard
one, and the packet separations remain free. -/
theorem profiles : P.seed.strip.dyadic.profiles.N = 64 ∧
    P.seed.strip.dyadic.cutoff = Heat.Bands.Cutoff.standard ∧ 2 ≤ P.seed.heat.N ∧
    P.parameters.dyadic.n = P.seed.strip.dyadic.n ∧ ∃ L, P.partitions.valid L :=
  ⟨P.seed.profiles.2.2.1,P.seed.standard,P.seed.profiles.1,rfl,P.parameters.separation⟩

/-- The five buffer types belong to the collection, which is fixed before its constants. -/
theorem tensors : CutoffData.types.members ⊆ P.types.members ∧
    ∃ CL : ℝ, 1 ≤ CL ∧ ∃ ε ∈ Ioc (0:ℝ) P.threshold, ε ≤ 1 ∧ CL * ε ≤ 1/4 ∧
      StripInputs.Result P.seed.strip P.types CL ε := by
  refine ⟨fun x hx => ?_,StripInputs.uniform P.seed.strip P.types⟩
  have h : x ∈ ({(0,0),(1,0),(0,1),(1,1),(0,2)} : Finset (ℕ × ℕ)) := hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  exacts [P.types.scalar,P.types.vector,P.types.covector,P.types.operator,P.types.covariant]

/-- Paired estimates on the auxiliary datum use the auxiliary metric twice, without a defect. -/
theorem paired (D : CutoffInput p) (V : Inversion.Seed) :
    SelectedParameters.reference D V = Inversion.Data D.g D.g V SelectedParameters.radius ∧
    D.g - D.g = 0 ∧
    Inversion.δ D.g D.g =
      Inversion.N (Inversion.defect (Inversion.G D.g)) + Inversion.N (Inversion.defect D.g) :=
  ⟨rfl,(SelectedParameters.conventions D).1,(SelectedParameters.conventions D).2.1⟩

variable (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold)

/-- The seed of a cap input in the graph range. -/
def U : Inversion.Seed := P.seed.U D hs P.basis

/-- The horizontal bases do not enter the seed. -/
theorem U_eq (B : StripSelection.Frame) : P.U D hs = P.seed.U D hs B :=
  P.seed.independent D hs P.basis B

/-- The seed inverts the auxiliary graph in the chosen horizontal basis and is glued to the affine
phase by the spatial cutoff. -/
theorem U_graph :
    (∀ w, ∀ z ∈ Continuity.box 2, (P.seed.graph D hs P.basis).u
      ((P.seed.graph D hs P.basis).X w z,w) = z.1) ∧
    (∀ x w, P.U D hs (x,w) = ⟪x,w.val⟫ +
      P.seed.spatial.φ x * ((P.seed.graph D hs P.basis).u (x,w) - ⟪x,w.val⟫)) ∧
    (∀ x : Ambient, 3/2 ≤ ‖x‖ → ∀ w : Sphere, P.U D hs (x,w) = ⟪x,w.val⟫) ∧
    ContMDiff (𝓘(ℝ,Ambient).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ (P.U D hs) := by
  obtain ⟨-,-,-,-,ha,hb,hc,hd⟩ := Optical.InitialCap.preparation_graph P.seed D hs P.basis
  exact ⟨ha,hb,hc,hd⟩

/-- At size zero the seed is affine. -/
theorem U_zero (hz : D.d.η.toReal = 0) (x : Ambient) (w : Sphere) :
    P.U D hs (x,w) = ⟪x,w.val⟫ :=
  congrFun (P.seed.affine D hs P.basis hz).2 (x,w)

end Preparation

/-- The size of a cap input in the completed Cartesian norms on the unit ball. -/
theorem input_size (D : CutoffInput p) :
    D.d.η = Cap.integer (Weighted.vol (Extension.Classical.B 1)) 2
        (fun x => D.d.g x - Extension.Classical.eSym) +
      Cap.integer (Weighted.vol (Extension.Classical.B 1)) 1 D.d.k ∧ D.d.η.toReal ≤ p.η₁ :=
  (Optical.InitialCap.preparation_input D).1

/-- The physical cap in normalized labels and the auxiliary pair formed from it. -/
theorem input_fields (D : CutoffInput p) (x : Ambient) :
    D.h x = D.g₀ ((4:ℝ) • x) ∧ D.l x = (4:ℝ) • D.k₀ ((4:ℝ) • x) ∧
    D.g x = 1 + p.cut.χ ((4:ℝ) • x) • (D.h x - 1) ∧
    D.k x = Extension.Classical.project (D.g x) (p.cut.χ ((4:ℝ) • x) • D.l x) :=
  (Optical.InitialCap.preparation_input D).2 x

/-- Uniform witnesses `(C,ε_sel)` of the selected inverse for the physical pair and the seed. The
constant is the explicit one of the Cauchy map. -/
structure InverseWitness (P : Preparation p) where
  ε : ℝ
  range : ε ∈ Ioc 0 p.η₁
  below : ε ≤ P.threshold
  inverse : ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ ε),
    SelectedInverse.Result D.h D.g (P.U D (hs.trans below))

/-- The constant of the selected inverse. -/
def InverseWitness.C {P : Preparation p} (_ : InverseWitness P) : ℝ := EnergyMap.cost 4

theorem InverseWitness.one_le {P : Preparation p} (W : InverseWitness P) : 1 ≤ W.C :=
  one_le_two.trans SelectedInverse.cost_ge

/-- The strip preparation of the seed itself admits uniform inverse witnesses. -/
theorem exists_inverse (P : Preparation p) : Nonempty (InverseWitness P) := by
  obtain ⟨M,hM,δ,hδ,he⟩ := SelectedAngular.uniform P.seed.strip
  let W : SelectedSeed.Selection P.parameters := ⟨P.seed.strip,rfl,M,δ,hM,hδ,he⟩
  obtain ⟨L⟩ := SelectedGraphs.constants W.strip P.parameters.spatial
  obtain ⟨ε,hε,ht,H⟩ := SelectedInverse.uniform P.parameters W L
  refine ⟨⟨ε,hε,ht.trans ((min_le_left ..).trans W.below),fun D hs => ?_⟩⟩
  obtain ⟨ha,hb⟩ := H D hs P.basis
  exact ⟨SelectedInverse.cost_ge,ha.orderings minus,SelectedInverse.signs _,hb⟩

end Curvature.Strategy.Provisional
