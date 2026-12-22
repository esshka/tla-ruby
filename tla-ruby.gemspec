# frozen_string_literal: true

Gem::Specification.new do |spec|
  spec.name = "tla-ruby"
  spec.version = "0.1.0"
  spec.summary = "Model check Ruby code with TLA+"
  spec.authors = ["esshka"]
  spec.files = Dir["lib/**/*.rb", "exe/*", "README.md"]
  spec.bindir = "exe"
  spec.executables = ["tla"]
  spec.required_ruby_version = ">= 3.2"
  spec.add_dependency "prism", "~> 1.9"
  spec.add_dependency "rbs", "~> 4.0"
  spec.add_development_dependency "minitest", ">= 5.16"
end
