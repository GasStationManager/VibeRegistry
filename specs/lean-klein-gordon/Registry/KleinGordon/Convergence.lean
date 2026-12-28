import Registry.KleinGordon.C19Continuum

namespace KleinGordonFormal

open Filter
open scoped Topology

structure ScalarPhase where
  position : Site → ℝ
  velocity : Site → ℝ

def UniformBound (u : Site → ℝ) (M : ℝ) : Prop := ∀ x, |u x| ≤ M

def ScalarPhase.sub (a b : ScalarPhase) : ScalarPhase :=
  ⟨fun x => a.position x - b.position x, fun x => a.velocity x - b.velocity x⟩

def PhaseBound (s : ScalarPhase) (M : ℝ) : Prop :=
  UniformBound s.position M ∧ UniformBound s.velocity M

def PhaseErrorBound (a b : ScalarPhase) (M : ℝ) : Prop := PhaseBound (a.sub b) M

/-- A vanishing uniform phase error controls both readings at every site. -/
theorem phaseErrorBound_tendsto_zero {α : Type*} {l : Filter α}
    (reference lattice : α → ScalarPhase) (error : α → ℝ)
    (hbound : ∀ a, PhaseErrorBound (reference a) (lattice a) (error a))
    (herror : Tendsto error l (𝓝 0)) :
    (∀ x, Tendsto (fun a => (reference a).position x - (lattice a).position x) l (𝓝 0)) ∧
    (∀ x, Tendsto (fun a => (reference a).velocity x - (lattice a).velocity x) l (𝓝 0)) := by sorry

end KleinGordonFormal
